-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Fold.letter_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:55:26.916892+00:00
-- url     : https://prove2.me/submissions/ed401e58-67d7-40b8-b369-86c1fe63faa9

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
import Theorems.hex_41.hex_db.Thm_OAI_NumberTheory_ABC_Decoder_simple_add_q842
import Theorems.hex_75.hex_be.Thm_OAI_NumberTheory_ABC_Effective_Fold_IdTrip_batch_q842
import Theorems.hex_ee.hex_ca.Thm_OAI_NumberTheory_ABC_Effective_Fold_IdTrip_mono_q842
import Theorems.hex_f4.hex_b7.Thm_OAI_NumberTheory_ABC_Effective_Fold_IdTrip_rematch_q842
import Theorems.hex_4d.hex_28.Thm_OAI_NumberTheory_ABC_Effective_Fold_Tiny_simple_q842
import Theorems.hex_0f.hex_c1.Thm_OAI_NumberTheory_ABC_Effective_Fold_ec83087_5746_1_663_q842
import Theorems.hex_44.hex_0c.Thm_OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_9284_q842
import Theorems.hex_c4.hex_40.Thm_OAI_NumberTheory_ABC_Effective_Fold_hermite_idTrip_q842
import Theorems.hex_8e.hex_58.Thm_OAI_NumberTheory_ABC_Effective_Fold_stable_q842
import Theorems.hex_52.hex_44.Thm_OAI_NumberTheory_ABC_Effective_Params_X_pos_q842
import Theorems.hex_50.hex_45.Thm_OAI_NumberTheory_ABC_Effective_Params_bounds_q842
import Theorems.hex_b1.hex_b7.Thm_OAI_NumberTheory_ABC_Effective_Params_prime_q842
import Theorems.hex_ce.hex_bc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLt_q842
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
import Theorems.hex_b5.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_one_q842
import Theorems.hex_e6.hex_da.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_pow_q842
import Theorems.hex_cf.hex_b6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_abs_rules_q842
import Theorems.hex_b3.hex_95.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq_q842
import Theorems.hex_d1.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_q842
import Theorems.hex_4f.hex_fb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_int_nat_q842
import Theorems.hex_41.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_inv_rules_q842
import Theorems.hex_e4.hex_e6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_q842
import Theorems.hex_2c.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_q842
import Theorems.hex_1e.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_q842
import Theorems.hex_a9.hex_e8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules_q842
import Theorems.hex_b0.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_q842
import Theorems.hex_b7.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_q842
import Theorems.hex_0c.hex_62.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_q842
import Theorems.hex_54.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_q842
import Theorems.hex_7d.hex_b7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_q842
import Theorems.hex_77.hex_17.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS_q842
import Theorems.hex_51.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_q842
import Theorems.hex_26.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_q842
import Theorems.hex_b2.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_q842
import Theorems.hex_38.hex_56.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_q842
import Theorems.hex_21.hex_9a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_skipGuard_q842

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_CongruenceBridge
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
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

private lemma match_batch {x y : I × J → M}
    (m : ∀ j, Match (fun i => x (i, j)) (fun i => y (i, j)) e) :
    Match x y e := by
  choose π hπ using m
  let f := Equiv.prodCongrLeft π
  refine ⟨f, ?_⟩
  let E : {a // x a ≠ y (f a)} ≃ Σ j, {i // x (i, j) ≠ y (π j i, j)} :=
    ⟨fun ⟨⟨i, j⟩, hj⟩ => ⟨j, i, hj⟩, fun ⟨j, i, hj⟩ => ⟨(i, j), hj⟩,
     fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr E, Nat.card_sigma, Nat.cast_sum]
  refine (Finset.sum_le_sum (fun j _ => hπ j)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
    Nat.cast_mul, mul_comm, mul_assoc]

end

/-! ## The padded list -/

section

variable {p : Params} {L : ℝ} {m ν : ℕ}

local notation "W" => p.X ^ 20  -- letter truncation, larger than masks being compared
local notation "ε" => 1 / p.X ^ 70  -- per-operation leakage or mismatch allowance
local notation "Idx" => Box p.s L × Slot m ν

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
private theorem ec83087_4450_1_1562 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) ec83087_4450_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_397) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_397 ec83087_4450_1_51 (ec83087_4450_1_1054 p) (ec83087_4450_1_1555 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1563 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_397 (ec83087_4450_1_1054 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_397 ec83087_4450_1_51 (ec83087_4450_1_1054 p) (ec83087_4450_1_1555 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1565 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_387 (ec83087_4450_1_1023 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_387 (ec83087_4450_1_455 p) (ec83087_4450_1_1023 p) (ec83087_4450_1_1563 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1567 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (ec83087_4450_1_455 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_387) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_387 (ec83087_4450_1_455 p) (ec83087_4450_1_1023 p) (ec83087_4450_1_1563 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1568 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_4450_1_121 ec83087_4450_1_50) ec83087_4450_1_990 → @Eq Real ec83087_4450_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_4450_1_121 ec83087_4450_1_50) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_815 ec83087_4450_1_990) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1194 p L m ν ec83087_4450_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_4450_1_121 ec83087_4450_1_50) ec83087_4450_1_815 ec83087_4450_1_990 (ec83087_4450_1_1561 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1572 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_51 ec83087_4450_1_814 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_455 p) ec83087_4450_1_51) (Nat.add ec83087_4450_1_812 ec83087_4450_1_814) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1200 p L m ν (ec83087_4450_1_455 p) ec83087_4450_1_51 ec83087_4450_1_812 ec83087_4450_1_814 (ec83087_4450_1_1567 p L m ν)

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
private theorem ec83087_4450_1_1689 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_455 p) ec83087_4450_1_51) (Nat.add ec83087_4450_1_812 ec83087_4450_1_814) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1572 p L m ν (ec83087_4450_1_1562 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1698 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_4450_1_50) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec83087_4450_1_423) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_848 ec83087_4450_1_788) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1546 p L m ν (ec83087_4450_1_1623 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1700 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_848 ec83087_4450_1_788) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1698 p L m ν (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 3) (nat_lit 256) (nat_lit 405) (nat_lit 406) ((by decide +kernel)) ((by decide +kernel))).2

omit fit hm hL in
private theorem ec83087_4450_1_1715 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @Eq Real (ec83087_4450_1_629 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_455 p) ec83087_4450_1_51) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_937 ec83087_4450_1_980) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1354 p L m ν (ec83087_4450_1_1689 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1718 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_937 ec83087_4450_1_980) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1715 p L m ν ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec83087_4450_1_620 p) (ec83087_4450_1_432 p) Bool.false (nat_lit 12) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec83087_4450_1_405 (ec83087_4450_1_432 p) Bool.false (nat_lit 12) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 12))) ((by decide +kernel))).1 ((ec83087_4450_1_373 p).1 (ec83087_4450_1_1175 p)))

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
private theorem ec83087_5475_1_17 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

omit fit hP hm hL in
private theorem ec83087_5475_1_41 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5475_1_23 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5475_1_23 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5475_1_23 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5475_1_23 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5475_1_23 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5475_1_23 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5475_1_23 p) → @LE.le Real Real.instLE (ec83087_5475_1_23 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5475_1_23 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec83087_5475_1_23 p)

omit fit hP hm hL in
private theorem ec83087_5475_1_48 :
    ∀ (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @Eq Real (@Int.cast Real Real.instIntCast (@Nat.cast Int instNatCastInt (ec83087_5475_1_42 m ν j))) (@Nat.cast Real Real.instNatCast (ec83087_5475_1_42 m ν j)) :=
  fun (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.int_nat_q842 (ec83087_5475_1_42 m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_49 :
    ∀ (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec83087_5475_1_42 m ν j)) :=
  fun (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (ec83087_5475_1_42 m ν j)).1

omit fit hP hm hL in
private theorem ec83087_5475_1_61 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5475_1_23 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5475_1_23 p) ec83087_5475_1_25)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5475_1_23 p) ec83087_5475_1_25)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5475_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5475_1_23 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5475_1_23 p) → @LE.le Real Real.instLE (ec83087_5475_1_23 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5475_1_23 p) ec83087_5475_1_25) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5475_1_41 p ec83087_5475_1_25 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_5475_1_65 :
    ∀ (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5475_1_58 m ν j) → @Eq Real (@abs Real Real.lattice Real.instAddGroup (ec83087_5475_1_58 m ν j)) (ec83087_5475_1_58 m ν j)) (And (@LE.le Real Real.instLE (ec83087_5475_1_58 m ν j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@abs Real Real.lattice Real.instAddGroup (ec83087_5475_1_58 m ν j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5475_1_58 m ν j))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@abs Real Real.lattice Real.instAddGroup (ec83087_5475_1_58 m ν j))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5475_1_58 m ν j)))) :=
  fun (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.abs_rules_q842 Bool.false (ec83087_5475_1_58 m ν j)).2.2.2

omit fit hP hm hL in
private theorem ec83087_5475_1_67 :
    ∀ (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast (ec83087_5475_1_42 m ν j)) (@Nat.cast Real Real.instNatCast m) :=
  fun (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt_q842 (ec83087_5475_1_42 m ν j) m (@Fin.isLt m (ec83087_5475_1_32 m ν j))).1

omit fit hP hm hL in
private theorem ec83087_5475_1_74 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_5475_1_68 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_5475_1_68 p))) (ec83087_5475_1_68 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec83087_5475_1_68 p)

omit fit hP hm hL in
private theorem ec83087_5475_1_78 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_5475_1_68 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5475_1_74 p).1

omit fit hP hm hL in
private theorem ec83087_5475_1_88 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_5475_1_84 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_5475_1_84 p))) (ec83087_5475_1_84 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec83087_5475_1_84 p)

omit fit hP hm hL in
private theorem ec83087_5475_1_91 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_5475_1_87 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_5475_1_87 p))) (ec83087_5475_1_87 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec83087_5475_1_87 p)

omit fit hP hm hL in
private theorem ec83087_5475_1_102 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec83087_5475_1_72 ec83087_5475_1_27) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec83087_5475_1_27) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec83087_5475_1_27) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec83087_5475_1_72 ec83087_5475_1_27 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

omit fit hP hm hL in
private theorem ec83087_5475_1_116 :
    ∀ (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5475_1_9 m) :=
  fun (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5475_1_51 m ν j) (ec83087_5475_1_9 m) (ec83087_5475_1_49 m ν j) (ec83087_5475_1_67 m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_132 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_5475_1_20 ec83087_5475_1_124 ec83087_5475_1_20 ec83087_5475_1_124 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec83087_5475_1_20 ec83087_5475_1_124

omit fit hP hm hL in
private theorem ec83087_5475_1_133 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_5475_1_20 ec83087_5475_1_124 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_5475_1_20 ec83087_5475_1_124) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5475_1_20 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec83087_5475_1_20 ec83087_5475_1_124

omit fit hP hm hL in
private theorem ec83087_5475_1_135 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_5475_1_20 ec83087_5475_1_124 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_5475_1_20 ec83087_5475_1_124) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5475_1_20 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec83087_5475_1_20 ec83087_5475_1_124

omit fit hP hm hL in
private theorem ec83087_5475_1_245 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_5475_1_20 ec83087_5475_1_124 ec83087_5475_1_3 ec83087_5475_1_52 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec83087_5475_1_20 ec83087_5475_1_124 ec83087_5475_1_3 ec83087_5475_1_108 ec83087_5475_1_52 ec83087_5475_1_132

omit fit hP hm hL in
private theorem ec83087_5475_1_358 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5475_1_108 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec83087_5475_1_20 ec83087_5475_1_124 (Nat.add ec83087_5475_1_55 ec83087_5475_1_69) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5475_1_108 (nat_lit 0) (ec83087_5475_1_31 ec83087_5475_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec83087_5475_1_131) (ec83087_5475_1_133 ec83087_5475_1_3 ec83087_5475_1_108 ec83087_5475_1_52 ec83087_5475_1_132) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_5475_1_131 ec83087_5475_1_55 ec83087_5475_1_69 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_5475_1_131 ec83087_5475_1_46 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_5475_1_131 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5475_1_28 (nat_lit 0) ec83087_5475_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec83087_5475_1_131) (ec83087_5475_1_135 (nat_lit 1) ec83087_5475_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec83087_5475_1_245) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_5475_1_131 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec83087_5475_1_28) ec83087_5475_1_108 ec83087_5475_1_44 ec83087_5475_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_5475_1_131 ec83087_5475_1_28 ec83087_5475_1_35 (nat_lit 10000000000) (ec83087_5475_1_133 (nat_lit 1) ec83087_5475_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec83087_5475_1_245)) (ec83087_5475_1_135 ec83087_5475_1_3 ec83087_5475_1_108 ec83087_5475_1_52 ec83087_5475_1_132) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec83087_5475_1_108 ec83087_5475_1_28 Bool.false (nat_lit 10000000000) (nat_lit 0) ec83087_5475_1_102)))

omit fit hP hm hL in
private theorem ec83087_5475_1_365 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_366 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 69267669445663338253178485716) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 69267669445663338253178485716) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5475_1_139 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_367 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 69267669445663338253178485716) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 69267669445663338253178485716) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_368 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 69267669445663338253178485716) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 69267669445663338253178485716) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5475_1_139 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_369 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5475_1_364 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_370 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5475_1_364 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_371 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_5475_1_364 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_372 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5475_1_364 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_373 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5475_1_364 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_374 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_5475_1_364 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_375 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec83087_5475_1_364 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_376 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5475_1_364 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_377 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_5475_1_364 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_379 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) ec83087_5475_1_82 ec83087_5475_1_154 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_5475_1_82) (Nat.mul n ec83087_5475_1_154) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_376 p m ν j ec83087_5475_1_82 ec83087_5475_1_154

omit fit hP hm hL in
private theorem ec83087_5475_1_383 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j) ec83087_5475_1_138 (ec83087_5475_1_362 p m ν j) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_367 p m ν j ec83087_5475_1_138 (ec83087_5475_1_96 p) (ec83087_5475_1_362 p m ν j) (ec83087_5475_1_365 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_384 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j) ec83087_5475_1_137 (ec83087_5475_1_360 p m ν j) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_367 p m ν j ec83087_5475_1_137 (ec83087_5475_1_125 p) (ec83087_5475_1_360 p m ν j) (ec83087_5475_1_383 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_385 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5475_1_40 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5475_1_139 ec83087_5475_1_136) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_368 p m ν j ec83087_5475_1_136 (ec83087_5475_1_40 p) (ec83087_5475_1_359 p m ν j) (ec83087_5475_1_384 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_386 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (ec83087_5475_1_40 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5475_1_139 ec83087_5475_1_136) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_366 p m ν j ec83087_5475_1_136 (ec83087_5475_1_40 p) (ec83087_5475_1_359 p m ν j) (ec83087_5475_1_384 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_387 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j) ec83087_5475_1_136 (ec83087_5475_1_359 p m ν j) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_367 p m ν j ec83087_5475_1_136 (ec83087_5475_1_40 p) (ec83087_5475_1_359 p m ν j) (ec83087_5475_1_384 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_388 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec83087_5475_1_40 p))) (Nat.mul (nat_lit 10000) ec83087_5475_1_227) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_370 p m ν j (ec83087_5475_1_40 p) ec83087_5475_1_227 (nat_lit 10000) (ec83087_5475_1_385 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_389 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j) ec83087_5475_1_134 (ec83087_5475_1_357 p m ν j) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_367 p m ν j ec83087_5475_1_134 (ec83087_5475_1_93 p) (ec83087_5475_1_357 p m ν j) (ec83087_5475_1_387 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_390 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5475_1_93 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5475_1_139 ec83087_5475_1_134) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_368 p m ν j ec83087_5475_1_134 (ec83087_5475_1_93 p) (ec83087_5475_1_357 p m ν j) (ec83087_5475_1_387 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_391 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (ec83087_5475_1_93 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5475_1_139 ec83087_5475_1_134) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_366 p m ν j ec83087_5475_1_134 (ec83087_5475_1_93 p) (ec83087_5475_1_357 p m ν j) (ec83087_5475_1_387 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_392 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (ec83087_5475_1_93 p) ec83087_5475_1_222 → @Eq Real (ec83087_5475_1_93 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec83087_5475_1_40 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_230 ec83087_5475_1_222) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_374 p m ν j (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec83087_5475_1_40 p)) (ec83087_5475_1_93 p) ec83087_5475_1_230 ec83087_5475_1_222 (ec83087_5475_1_388 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_393 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_5475_1_93 p))) (Nat.mul (nat_lit 65536) ec83087_5475_1_223) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_370 p m ν j (ec83087_5475_1_93 p) ec83087_5475_1_223 (nat_lit 65536) (ec83087_5475_1_390 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_394 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (ec83087_5475_1_39 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5475_1_139 ec83087_5475_1_130) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_366 p m ν j ec83087_5475_1_130 (ec83087_5475_1_39 p) (ec83087_5475_1_355 p m ν j) (ec83087_5475_1_389 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_395 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j) ec83087_5475_1_130 (ec83087_5475_1_355 p m ν j) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_367 p m ν j ec83087_5475_1_130 (ec83087_5475_1_39 p) (ec83087_5475_1_355 p m ν j) (ec83087_5475_1_389 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_396 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5475_1_39 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5475_1_139 ec83087_5475_1_130) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_368 p m ν j ec83087_5475_1_130 (ec83087_5475_1_39 p) (ec83087_5475_1_355 p m ν j) (ec83087_5475_1_389 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_397 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5475_1_84 p) ec83087_5475_1_43) ec83087_5475_1_247 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_5475_1_93 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5475_1_84 p) ec83087_5475_1_43) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_226 ec83087_5475_1_247) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_372 p m ν j (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_5475_1_93 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5475_1_84 p) ec83087_5475_1_43) ec83087_5475_1_226 ec83087_5475_1_247 (ec83087_5475_1_393 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_398 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec83087_5475_1_39 p))) (Nat.mul (nat_lit 300) ec83087_5475_1_219) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_370 p m ν j (ec83087_5475_1_39 p) ec83087_5475_1_219 (nat_lit 300) (ec83087_5475_1_396 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_399 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_5475_1_39 p)) (Nat.mul (nat_lit 2) ec83087_5475_1_217) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_376 p m ν j (ec83087_5475_1_39 p) ec83087_5475_1_217 (nat_lit 2) (ec83087_5475_1_394 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_400 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j) ec83087_5475_1_128 (ec83087_5475_1_354 p m ν j) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_367 p m ν j ec83087_5475_1_128 (ec83087_5475_1_95 p) (ec83087_5475_1_354 p m ν j) (ec83087_5475_1_395 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_401 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5475_1_95 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5475_1_139 ec83087_5475_1_128) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_368 p m ν j ec83087_5475_1_128 (ec83087_5475_1_95 p) (ec83087_5475_1_354 p m ν j) (ec83087_5475_1_395 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_402 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (ec83087_5475_1_95 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5475_1_139 ec83087_5475_1_128) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_366 p m ν j ec83087_5475_1_128 (ec83087_5475_1_95 p) (ec83087_5475_1_354 p m ν j) (ec83087_5475_1_395 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_403 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (ec83087_5475_1_95 p) ec83087_5475_1_216 → @Eq Real (ec83087_5475_1_95 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec83087_5475_1_39 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_221 ec83087_5475_1_216) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_374 p m ν j (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec83087_5475_1_39 p)) (ec83087_5475_1_95 p) ec83087_5475_1_221 ec83087_5475_1_216 (ec83087_5475_1_398 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_404 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_5475_1_95 p))) (Nat.mul (nat_lit 65536) ec83087_5475_1_215) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_370 p m ν j (ec83087_5475_1_95 p) ec83087_5475_1_215 (nat_lit 65536) (ec83087_5475_1_401 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_405 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j) ec83087_5475_1_126 (ec83087_5475_1_353 p m ν j) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_367 p m ν j ec83087_5475_1_126 (ec83087_5475_1_62 m ν j) (ec83087_5475_1_353 p m ν j) (ec83087_5475_1_400 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_406 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5475_1_62 m ν j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5475_1_139 ec83087_5475_1_126) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_368 p m ν j ec83087_5475_1_126 (ec83087_5475_1_62 m ν j) (ec83087_5475_1_353 p m ν j) (ec83087_5475_1_400 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_407 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (ec83087_5475_1_62 m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5475_1_139 ec83087_5475_1_126) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_366 p m ν j ec83087_5475_1_126 (ec83087_5475_1_62 m ν j) (ec83087_5475_1_353 p m ν j) (ec83087_5475_1_400 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_408 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5475_1_87 p) ec83087_5475_1_43) ec83087_5475_1_244 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_5475_1_95 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5475_1_87 p) ec83087_5475_1_43) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_218 ec83087_5475_1_244) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_372 p m ν j (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_5475_1_95 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5475_1_87 p) ec83087_5475_1_43) ec83087_5475_1_218 ec83087_5475_1_244 (ec83087_5475_1_404 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_409 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (ec83087_5475_1_57 m ν j) ec83087_5475_1_173 → @Eq Real (ec83087_5475_1_62 m ν j) (ec83087_5475_1_57 m ν j) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_214 ec83087_5475_1_173) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_375 p m ν j (ec83087_5475_1_62 m ν j) (ec83087_5475_1_57 m ν j) ec83087_5475_1_214 ec83087_5475_1_173 (ec83087_5475_1_406 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_410 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5475_1_75 m ν j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5475_1_139 ec83087_5475_1_123) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_368 p m ν j ec83087_5475_1_123 (ec83087_5475_1_75 m ν j) (ec83087_5475_1_351 p m ν j) (ec83087_5475_1_405 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_411 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (ec83087_5475_1_75 m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5475_1_139 ec83087_5475_1_123) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_366 p m ν j ec83087_5475_1_123 (ec83087_5475_1_75 m ν j) (ec83087_5475_1_351 p m ν j) (ec83087_5475_1_405 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_412 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j) ec83087_5475_1_123 (ec83087_5475_1_351 p m ν j) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_367 p m ν j ec83087_5475_1_123 (ec83087_5475_1_75 m ν j) (ec83087_5475_1_351 p m ν j) (ec83087_5475_1_405 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_413 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @Eq Real (ec83087_5475_1_96 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_5475_1_39 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_232 ec83087_5475_1_224) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_375 p m ν j (ec83087_5475_1_96 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_5475_1_39 p)) ec83087_5475_1_232 ec83087_5475_1_224 (ec83087_5475_1_368 p m ν j ec83087_5475_1_138 (ec83087_5475_1_96 p) (ec83087_5475_1_362 p m ν j) (ec83087_5475_1_365 p m ν j)) (ec83087_5475_1_399 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_414 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_232 ec83087_5475_1_224) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_413 p m ν j (ec83087_5475_1_61 p).2.1

omit fit hP hm hL in
private theorem ec83087_5475_1_415 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (ec83087_5475_1_62 m ν j) ec83087_5475_1_213 → @Eq Real (ec83087_5475_1_75 m ν j) (ec83087_5475_1_62 m ν j) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_211 ec83087_5475_1_213) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_375 p m ν j (ec83087_5475_1_75 m ν j) (ec83087_5475_1_62 m ν j) ec83087_5475_1_211 ec83087_5475_1_213 (ec83087_5475_1_410 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_416 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.mul (Nat.succ (nat_lit 12799)) ec83087_5475_1_297) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_373 p m ν j ec83087_5475_1_297 Bool.false (nat_lit 12799) (ec83087_5475_1_414 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_417 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5475_1_68 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5475_1_139 ec83087_5475_1_120) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_368 p m ν j ec83087_5475_1_120 (ec83087_5475_1_68 p) (ec83087_5475_1_350 p m ν j) (ec83087_5475_1_412 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_418 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (ec83087_5475_1_68 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5475_1_139 ec83087_5475_1_120) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_366 p m ν j ec83087_5475_1_120 (ec83087_5475_1_68 p) (ec83087_5475_1_350 p m ν j) (ec83087_5475_1_412 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_419 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j) ec83087_5475_1_120 (ec83087_5475_1_350 p m ν j) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_367 p m ν j ec83087_5475_1_120 (ec83087_5475_1_68 p) (ec83087_5475_1_350 p m ν j) (ec83087_5475_1_412 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_420 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @Eq Real (ec83087_5475_1_93 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec83087_5475_1_40 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_230 ec83087_5475_1_222) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_392 p m ν j (ec83087_5475_1_391 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_421 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_230 ec83087_5475_1_222) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_420 p m ν j (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec83087_5475_1_22 p) ec83087_5475_1_19 ((by decide +kernel))).2.2.1

omit fit hP hm hL in
private theorem ec83087_5475_1_422 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) ec83087_5475_1_274 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_299 ec83087_5475_1_274) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_369 p m ν j ec83087_5475_1_299 ec83087_5475_1_274 Bool.false Bool.false (ec83087_5475_1_416 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_423 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) ec83087_5475_1_43 ec83087_5475_1_144 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5475_1_68 p) ec83087_5475_1_43) (Nat.add ec83087_5475_1_210 ec83087_5475_1_144) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_371 p m ν j (ec83087_5475_1_68 p) ec83087_5475_1_43 ec83087_5475_1_210 ec83087_5475_1_144 (ec83087_5475_1_418 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_424 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (ec83087_5475_1_86 p) ec83087_5475_1_207 → @Eq Real (ec83087_5475_1_86 p) (ec83087_5475_1_68 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_209 ec83087_5475_1_207) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_374 p m ν j (ec83087_5475_1_68 p) (ec83087_5475_1_86 p) ec83087_5475_1_209 ec83087_5475_1_207 (ec83087_5475_1_417 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_425 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.mul (Nat.succ (nat_lit 1099377410047999)) ec83087_5475_1_296) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_373 p m ν j ec83087_5475_1_296 Bool.false (nat_lit 1099377410047999) (ec83087_5475_1_421 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_426 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (ec83087_5475_1_86 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5475_1_139 ec83087_5475_1_117) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_366 p m ν j ec83087_5475_1_117 (ec83087_5475_1_86 p) (ec83087_5475_1_349 p m ν j) (ec83087_5475_1_419 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_427 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j) ec83087_5475_1_117 (ec83087_5475_1_349 p m ν j) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_367 p m ν j ec83087_5475_1_117 (ec83087_5475_1_86 p) (ec83087_5475_1_349 p m ν j) (ec83087_5475_1_419 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_428 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5475_1_86 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5475_1_139 ec83087_5475_1_117) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_368 p m ν j ec83087_5475_1_117 (ec83087_5475_1_86 p) (ec83087_5475_1_349 p m ν j) (ec83087_5475_1_419 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_429 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (ec83087_5475_1_75 m ν j) ec83087_5475_1_212 → @LT.lt Real Real.instLT (ec83087_5475_1_86 p) (ec83087_5475_1_75 m ν j) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_208 ec83087_5475_1_212) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_372 p m ν j (ec83087_5475_1_86 p) (ec83087_5475_1_75 m ν j) ec83087_5475_1_208 ec83087_5475_1_212 (ec83087_5475_1_428 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_430 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j) ec83087_5475_1_115 (ec83087_5475_1_346 p m ν j) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_367 p m ν j ec83087_5475_1_115 (ec83087_5475_1_129 p) (ec83087_5475_1_346 p m ν j) (ec83087_5475_1_427 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_431 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (ec83087_5475_1_129 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5475_1_139 ec83087_5475_1_115) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_366 p m ν j ec83087_5475_1_115 (ec83087_5475_1_129 p) (ec83087_5475_1_346 p m ν j) (ec83087_5475_1_427 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_432 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5475_1_129 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5475_1_139 ec83087_5475_1_115) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_368 p m ν j ec83087_5475_1_115 (ec83087_5475_1_129 p) (ec83087_5475_1_346 p m ν j) (ec83087_5475_1_427 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_433 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5475_1_125 p)) ec83087_5475_1_229 → @Eq Real (ec83087_5475_1_129 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5475_1_125 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_206 ec83087_5475_1_229) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_375 p m ν j (ec83087_5475_1_129 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5475_1_125 p)) ec83087_5475_1_206 ec83087_5475_1_229 (ec83087_5475_1_432 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_434 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (ec83087_5475_1_121 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5475_1_139 ec83087_5475_1_114) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_366 p m ν j ec83087_5475_1_114 (ec83087_5475_1_121 p) (ec83087_5475_1_344 p m ν j) (ec83087_5475_1_430 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_435 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j) ec83087_5475_1_114 (ec83087_5475_1_344 p m ν j) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_367 p m ν j ec83087_5475_1_114 (ec83087_5475_1_121 p) (ec83087_5475_1_344 p m ν j) (ec83087_5475_1_430 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_436 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5475_1_121 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5475_1_139 ec83087_5475_1_114) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_368 p m ν j ec83087_5475_1_114 (ec83087_5475_1_121 p) (ec83087_5475_1_344 p m ν j) (ec83087_5475_1_430 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_437 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (ec83087_5475_1_129 p) ec83087_5475_1_205 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5475_1_121 p) (ec83087_5475_1_129 p)) (Nat.add ec83087_5475_1_204 ec83087_5475_1_205) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_371 p m ν j (ec83087_5475_1_121 p) (ec83087_5475_1_129 p) ec83087_5475_1_204 ec83087_5475_1_205 (ec83087_5475_1_434 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_438 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5475_1_96 p) ec83087_5475_1_16) ec83087_5475_1_270 → @Eq Real (ec83087_5475_1_121 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5475_1_96 p) ec83087_5475_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_203 ec83087_5475_1_270) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_375 p m ν j (ec83087_5475_1_121 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5475_1_96 p) ec83087_5475_1_16) ec83087_5475_1_203 ec83087_5475_1_270 (ec83087_5475_1_436 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_439 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5475_1_202 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5475_1_139 ec83087_5475_1_113) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_368 p m ν j ec83087_5475_1_113 (ec83087_5475_1_202 p) (ec83087_5475_1_339 p m ν j) (ec83087_5475_1_435 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_440 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j) ec83087_5475_1_113 (ec83087_5475_1_339 p m ν j) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_367 p m ν j ec83087_5475_1_113 (ec83087_5475_1_202 p) (ec83087_5475_1_339 p m ν j) (ec83087_5475_1_435 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_441 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (ec83087_5475_1_202 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5475_1_139 ec83087_5475_1_113) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_366 p m ν j ec83087_5475_1_113 (ec83087_5475_1_202 p) (ec83087_5475_1_339 p m ν j) (ec83087_5475_1_435 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_442 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5475_1_121 p) (ec83087_5475_1_129 p)) ec83087_5475_1_280 → @Eq Real (ec83087_5475_1_202 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5475_1_121 p) (ec83087_5475_1_129 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_200 ec83087_5475_1_280) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_375 p m ν j (ec83087_5475_1_202 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5475_1_121 p) (ec83087_5475_1_129 p)) ec83087_5475_1_200 ec83087_5475_1_280 (ec83087_5475_1_439 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_443 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j) ec83087_5475_1_112 (ec83087_5475_1_338 p m ν j) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_367 p m ν j ec83087_5475_1_112 ec83087_5475_1_14 (ec83087_5475_1_338 p m ν j) (ec83087_5475_1_440 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_444 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5475_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5475_1_139 ec83087_5475_1_112) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_368 p m ν j ec83087_5475_1_112 ec83087_5475_1_14 (ec83087_5475_1_338 p m ν j) (ec83087_5475_1_440 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_445 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) ec83087_5475_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5475_1_139 ec83087_5475_1_112) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_366 p m ν j ec83087_5475_1_112 ec83087_5475_1_14 (ec83087_5475_1_338 p m ν j) (ec83087_5475_1_440 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_446 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @Eq Real (ec83087_5475_1_95 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec83087_5475_1_39 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_221 ec83087_5475_1_216) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_403 p m ν j (ec83087_5475_1_402 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_447 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_221 ec83087_5475_1_216) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_446 p m ν j (ec83087_5475_1_41 p ec83087_5475_1_26 ((by decide +kernel))).2.2.1

omit fit hP hm hL in
private theorem ec83087_5475_1_448 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_5475_1_14) (Nat.mul (nat_lit 256) ec83087_5475_1_196) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_376 p m ν j ec83087_5475_1_14 ec83087_5475_1_196 (nat_lit 256) (ec83087_5475_1_445 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_449 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_5475_1_14)) (Nat.mul (nat_lit 10) ec83087_5475_1_195) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_370 p m ν j ec83087_5475_1_14 ec83087_5475_1_195 (nat_lit 10) (ec83087_5475_1_444 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_450 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.mul (Nat.succ (nat_lit 720487979449057279999999)) ec83087_5475_1_294) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_373 p m ν j ec83087_5475_1_294 Bool.false (nat_lit 720487979449057279999999) (ec83087_5475_1_447 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_451 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j) ec83087_5475_1_110 (ec83087_5475_1_337 p m ν j) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_367 p m ν j ec83087_5475_1_110 ec83087_5475_1_15 (ec83087_5475_1_337 p m ν j) (ec83087_5475_1_443 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_452 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5475_1_15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5475_1_139 ec83087_5475_1_110) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_368 p m ν j ec83087_5475_1_110 ec83087_5475_1_15 (ec83087_5475_1_337 p m ν j) (ec83087_5475_1_443 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_453 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) ec83087_5475_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5475_1_139 ec83087_5475_1_110) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_366 p m ν j ec83087_5475_1_110 ec83087_5475_1_15 (ec83087_5475_1_337 p m ν j) (ec83087_5475_1_443 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_454 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @Eq Real (ec83087_5475_1_129 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5475_1_125 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_206 ec83087_5475_1_229) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_433 p m ν j (ec83087_5475_1_368 p m ν j ec83087_5475_1_137 (ec83087_5475_1_125 p) (ec83087_5475_1_360 p m ν j) (ec83087_5475_1_383 p m ν j))

omit fit hP hm hL in
private theorem ec83087_5475_1_455 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_206 ec83087_5475_1_229) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_454 p m ν j (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec83087_5475_1_122 p)).1

omit fit hP hm hL in
private theorem ec83087_5475_1_456 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) ec83087_5475_1_15 ec83087_5475_1_194 → @Eq Real ec83087_5475_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_5475_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_201 ec83087_5475_1_194) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_374 p m ν j (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_5475_1_14) ec83087_5475_1_15 ec83087_5475_1_201 ec83087_5475_1_194 (ec83087_5475_1_449 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_457 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) ec83087_5475_1_298 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_295 ec83087_5475_1_298) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_369 p m ν j ec83087_5475_1_295 ec83087_5475_1_298 Bool.false Bool.false (ec83087_5475_1_450 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_458 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j) ec83087_5475_1_107 (ec83087_5475_1_336 p m ν j) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_367 p m ν j ec83087_5475_1_107 ec83087_5475_1_12 (ec83087_5475_1_336 p m ν j) (ec83087_5475_1_451 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_459 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) ec83087_5475_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5475_1_139 ec83087_5475_1_107) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_366 p m ν j ec83087_5475_1_107 ec83087_5475_1_12 (ec83087_5475_1_336 p m ν j) (ec83087_5475_1_451 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_460 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5475_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5475_1_139 ec83087_5475_1_107) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_368 p m ν j ec83087_5475_1_107 ec83087_5475_1_12 (ec83087_5475_1_336 p m ν j) (ec83087_5475_1_451 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_461 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.mul (Nat.succ (nat_lit 12799)) ec83087_5475_1_292) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_373 p m ν j ec83087_5475_1_292 Bool.false (nat_lit 12799) (ec83087_5475_1_455 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_462 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) ec83087_5475_1_111 ec83087_5475_1_178 → @Eq Real ec83087_5475_1_111 ec83087_5475_1_12 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_191 ec83087_5475_1_178) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_374 p m ν j ec83087_5475_1_12 ec83087_5475_1_111 ec83087_5475_1_191 ec83087_5475_1_178 (ec83087_5475_1_460 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_463 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5475_1_10 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5475_1_139 ec83087_5475_1_104) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_368 p m ν j ec83087_5475_1_104 (ec83087_5475_1_10 p) (ec83087_5475_1_333 p m ν j) (ec83087_5475_1_458 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_464 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (ec83087_5475_1_10 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5475_1_139 ec83087_5475_1_104) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_366 p m ν j ec83087_5475_1_104 (ec83087_5475_1_10 p) (ec83087_5475_1_333 p m ν j) (ec83087_5475_1_458 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_465 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j) ec83087_5475_1_104 (ec83087_5475_1_333 p m ν j) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_367 p m ν j ec83087_5475_1_104 (ec83087_5475_1_10 p) (ec83087_5475_1_333 p m ν j) (ec83087_5475_1_458 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_466 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) ec83087_5475_1_251 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_293 ec83087_5475_1_251) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_369 p m ν j ec83087_5475_1_293 ec83087_5475_1_251 Bool.false Bool.false (ec83087_5475_1_461 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_467 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec83087_5475_1_10 p))) (Nat.mul (nat_lit 20) ec83087_5475_1_188) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_370 p m ν j (ec83087_5475_1_10 p) ec83087_5475_1_188 (nat_lit 20) (ec83087_5475_1_463 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_468 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 80) (ec83087_5475_1_10 p)) (Nat.mul (nat_lit 80) ec83087_5475_1_187) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_376 p m ν j (ec83087_5475_1_10 p) ec83087_5475_1_187 (nat_lit 80) (ec83087_5475_1_464 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_469 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5475_1_84 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5475_1_139 ec83087_5475_1_103) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_368 p m ν j ec83087_5475_1_103 (ec83087_5475_1_84 p) (ec83087_5475_1_331 p m ν j) (ec83087_5475_1_465 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_470 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (ec83087_5475_1_84 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5475_1_139 ec83087_5475_1_103) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_366 p m ν j ec83087_5475_1_103 (ec83087_5475_1_84 p) (ec83087_5475_1_331 p m ν j) (ec83087_5475_1_465 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_471 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j) ec83087_5475_1_103 (ec83087_5475_1_331 p m ν j) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_367 p m ν j ec83087_5475_1_103 (ec83087_5475_1_84 p) (ec83087_5475_1_331 p m ν j) (ec83087_5475_1_465 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_472 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @Eq Real (ec83087_5475_1_75 m ν j) (ec83087_5475_1_62 m ν j) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_211 ec83087_5475_1_213) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_415 p m ν j (ec83087_5475_1_407 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_473 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_211 ec83087_5475_1_213) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_472 p m ν j (ec83087_5475_1_65 m ν j).2.2

omit fit hP hm hL in
private theorem ec83087_5475_1_474 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (ec83087_5475_1_80 p) ec83087_5475_1_149 → @Eq Real (ec83087_5475_1_80 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec83087_5475_1_10 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_189 ec83087_5475_1_149) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_374 p m ν j (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec83087_5475_1_10 p)) (ec83087_5475_1_80 p) ec83087_5475_1_189 ec83087_5475_1_149 (ec83087_5475_1_467 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_475 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) ec83087_5475_1_43 ec83087_5475_1_144 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5475_1_84 p) ec83087_5475_1_43) (Nat.add ec83087_5475_1_186 ec83087_5475_1_144) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_371 p m ν j (ec83087_5475_1_84 p) ec83087_5475_1_43 ec83087_5475_1_186 ec83087_5475_1_144 (ec83087_5475_1_470 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_476 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (ec83087_5475_1_98 p) ec83087_5475_1_183 → @Eq Real (ec83087_5475_1_98 p) (ec83087_5475_1_84 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_185 ec83087_5475_1_183) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_374 p m ν j (ec83087_5475_1_84 p) (ec83087_5475_1_98 p) ec83087_5475_1_185 ec83087_5475_1_183 (ec83087_5475_1_469 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_477 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (ec83087_5475_1_98 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5475_1_139 ec83087_5475_1_101) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_366 p m ν j ec83087_5475_1_101 (ec83087_5475_1_98 p) (ec83087_5475_1_326 p m ν j) (ec83087_5475_1_471 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_478 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j) ec83087_5475_1_101 (ec83087_5475_1_326 p m ν j) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_367 p m ν j ec83087_5475_1_101 (ec83087_5475_1_98 p) (ec83087_5475_1_326 p m ν j) (ec83087_5475_1_471 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_479 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5475_1_98 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5475_1_139 ec83087_5475_1_101) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_368 p m ν j ec83087_5475_1_101 (ec83087_5475_1_98 p) (ec83087_5475_1_326 p m ν j) (ec83087_5475_1_471 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_480 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.mul (Nat.succ (nat_lit 12799)) ec83087_5475_1_289) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_373 p m ν j ec83087_5475_1_289 Bool.false (nat_lit 12799) (ec83087_5475_1_473 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_481 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (ec83087_5475_1_10 p) ec83087_5475_1_187 → @LE.le Real Real.instLE (ec83087_5475_1_98 p) (ec83087_5475_1_10 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_184 ec83087_5475_1_187) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_377 p m ν j (ec83087_5475_1_98 p) (ec83087_5475_1_10 p) ec83087_5475_1_184 ec83087_5475_1_187 (ec83087_5475_1_479 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_482 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (ec83087_5475_1_87 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5475_1_139 ec83087_5475_1_100) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_366 p m ν j ec83087_5475_1_100 (ec83087_5475_1_87 p) (ec83087_5475_1_319 p m ν j) (ec83087_5475_1_478 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_483 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5475_1_87 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5475_1_139 ec83087_5475_1_100) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_368 p m ν j ec83087_5475_1_100 (ec83087_5475_1_87 p) (ec83087_5475_1_319 p m ν j) (ec83087_5475_1_478 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_484 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j) ec83087_5475_1_100 (ec83087_5475_1_319 p m ν j) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_367 p m ν j ec83087_5475_1_100 (ec83087_5475_1_87 p) (ec83087_5475_1_319 p m ν j) (ec83087_5475_1_478 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_485 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) ec83087_5475_1_43 ec83087_5475_1_144 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5475_1_87 p) ec83087_5475_1_43) (Nat.add ec83087_5475_1_182 ec83087_5475_1_144) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_371 p m ν j (ec83087_5475_1_87 p) ec83087_5475_1_43 ec83087_5475_1_182 ec83087_5475_1_144 (ec83087_5475_1_482 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_486 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (ec83087_5475_1_99 p) ec83087_5475_1_179 → @Eq Real (ec83087_5475_1_99 p) (ec83087_5475_1_87 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_181 ec83087_5475_1_179) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_374 p m ν j (ec83087_5475_1_87 p) (ec83087_5475_1_99 p) ec83087_5475_1_181 ec83087_5475_1_179 (ec83087_5475_1_483 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_487 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (ec83087_5475_1_99 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5475_1_139 ec83087_5475_1_97) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_366 p m ν j ec83087_5475_1_97 (ec83087_5475_1_99 p) (ec83087_5475_1_317 p m ν j) (ec83087_5475_1_484 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_488 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5475_1_99 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5475_1_139 ec83087_5475_1_97) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_368 p m ν j ec83087_5475_1_97 (ec83087_5475_1_99 p) (ec83087_5475_1_317 p m ν j) (ec83087_5475_1_484 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_489 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j) ec83087_5475_1_97 (ec83087_5475_1_317 p m ν j) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_367 p m ν j ec83087_5475_1_97 (ec83087_5475_1_99 p) (ec83087_5475_1_317 p m ν j) (ec83087_5475_1_484 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_490 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (ec83087_5475_1_40 p) ec83087_5475_1_225 → @LE.le Real Real.instLE (ec83087_5475_1_99 p) (ec83087_5475_1_40 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_180 ec83087_5475_1_225) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_377 p m ν j (ec83087_5475_1_99 p) (ec83087_5475_1_40 p) ec83087_5475_1_180 ec83087_5475_1_225 (ec83087_5475_1_488 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_491 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j) ec83087_5475_1_89 (ec83087_5475_1_309 p m ν j) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_367 p m ν j ec83087_5475_1_89 ec83087_5475_1_111 (ec83087_5475_1_309 p m ν j) (ec83087_5475_1_489 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_492 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5475_1_111) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5475_1_139 ec83087_5475_1_89) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_368 p m ν j ec83087_5475_1_89 ec83087_5475_1_111 (ec83087_5475_1_309 p m ν j) (ec83087_5475_1_489 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_493 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) ec83087_5475_1_111 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5475_1_139 ec83087_5475_1_89) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_366 p m ν j ec83087_5475_1_89 ec83087_5475_1_111 (ec83087_5475_1_309 p m ν j) (ec83087_5475_1_489 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_494 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @LT.lt Real Real.instLT (ec83087_5475_1_86 p) (ec83087_5475_1_75 m ν j) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_208 ec83087_5475_1_212) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_429 p m ν j (ec83087_5475_1_411 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_495 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (ec83087_5475_1_39 p) ec83087_5475_1_217 → @LE.le Real Real.instLE ec83087_5475_1_111 (ec83087_5475_1_39 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_177 ec83087_5475_1_217) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_377 p m ν j ec83087_5475_1_111 (ec83087_5475_1_39 p) ec83087_5475_1_177 ec83087_5475_1_217 (ec83087_5475_1_492 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_496 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j) ec83087_5475_1_79 (ec83087_5475_1_302 p m ν j) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_367 p m ν j ec83087_5475_1_79 (ec83087_5475_1_29 m) (ec83087_5475_1_302 p m ν j) (ec83087_5475_1_491 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_497 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (ec83087_5475_1_29 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5475_1_139 ec83087_5475_1_79) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_366 p m ν j ec83087_5475_1_79 (ec83087_5475_1_29 m) (ec83087_5475_1_302 p m ν j) (ec83087_5475_1_491 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_498 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5475_1_29 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5475_1_139 ec83087_5475_1_79) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_368 p m ν j ec83087_5475_1_79 (ec83087_5475_1_29 m) (ec83087_5475_1_302 p m ν j) (ec83087_5475_1_491 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_499 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @Eq Real (ec83087_5475_1_86 p) (ec83087_5475_1_68 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_209 ec83087_5475_1_207) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_424 p m ν j (ec83087_5475_1_426 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_500 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_209 ec83087_5475_1_207) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_499 p m ν j (ec83087_5475_1_74 p).2

omit fit hP hm hL in
private theorem ec83087_5475_1_501 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j) ec83087_5475_1_73 (ec83087_5475_1_290 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_367 p m ν j ec83087_5475_1_73 (ec83087_5475_1_57 m ν j) (ec83087_5475_1_290 p) (ec83087_5475_1_496 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_502 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5475_1_57 m ν j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5475_1_139 ec83087_5475_1_73) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_368 p m ν j ec83087_5475_1_73 (ec83087_5475_1_57 m ν j) (ec83087_5475_1_290 p) (ec83087_5475_1_496 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_503 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (ec83087_5475_1_57 m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5475_1_139 ec83087_5475_1_73) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_366 p m ν j ec83087_5475_1_73 (ec83087_5475_1_57 m ν j) (ec83087_5475_1_290 p) (ec83087_5475_1_496 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_504 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (ec83087_5475_1_202 p) ec83087_5475_1_198 → @LE.le Real Real.instLE (ec83087_5475_1_29 m) (ec83087_5475_1_202 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_176 ec83087_5475_1_198) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_377 p m ν j (ec83087_5475_1_29 m) (ec83087_5475_1_202 p) ec83087_5475_1_176 ec83087_5475_1_198 (ec83087_5475_1_498 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_505 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.mul (Nat.succ (nat_lit 12799)) ec83087_5475_1_282) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_373 p m ν j ec83087_5475_1_282 Bool.false (nat_lit 12799) (ec83087_5475_1_500 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_506 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (ec83087_5475_1_29 m) ec83087_5475_1_175 → @LT.lt Real Real.instLT (ec83087_5475_1_57 m ν j) (ec83087_5475_1_29 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_174 ec83087_5475_1_175) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_372 p m ν j (ec83087_5475_1_57 m ν j) (ec83087_5475_1_29 m) ec83087_5475_1_174 ec83087_5475_1_175 (ec83087_5475_1_502 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_507 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (ec83087_5475_1_81 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5475_1_139 ec83087_5475_1_63) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_366 p m ν j ec83087_5475_1_63 (ec83087_5475_1_81 p) (ec83087_5475_1_269 p) (ec83087_5475_1_501 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_508 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j) ec83087_5475_1_63 (ec83087_5475_1_269 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_367 p m ν j ec83087_5475_1_63 (ec83087_5475_1_81 p) (ec83087_5475_1_269 p) (ec83087_5475_1_501 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_509 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5475_1_81 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5475_1_139 ec83087_5475_1_63) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_368 p m ν j ec83087_5475_1_63 (ec83087_5475_1_81 p) (ec83087_5475_1_269 p) (ec83087_5475_1_501 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_510 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5475_1_81 p))) ec83087_5475_1_172 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec83087_5475_1_364 p m ν j) (ec83087_5475_1_81 p) ec83087_5475_1_172 (ec83087_5475_1_507 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_511 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (ec83087_5475_1_94 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5475_1_139 ec83087_5475_1_60) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_366 p m ν j ec83087_5475_1_60 (ec83087_5475_1_94 p) (ec83087_5475_1_240 p) (ec83087_5475_1_508 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_512 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j) ec83087_5475_1_60 (ec83087_5475_1_240 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_367 p m ν j ec83087_5475_1_60 (ec83087_5475_1_94 p) (ec83087_5475_1_240 p) (ec83087_5475_1_508 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_513 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5475_1_94 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5475_1_139 ec83087_5475_1_60) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_368 p m ν j ec83087_5475_1_60 (ec83087_5475_1_94 p) (ec83087_5475_1_240 p) (ec83087_5475_1_508 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_514 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 80) (ec83087_5475_1_10 p)) ec83087_5475_1_190 → @Eq Real (ec83087_5475_1_81 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 80) (ec83087_5475_1_10 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_171 ec83087_5475_1_190) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_375 p m ν j (ec83087_5475_1_81 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 80) (ec83087_5475_1_10 p)) ec83087_5475_1_171 ec83087_5475_1_190 (ec83087_5475_1_509 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_515 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (ec83087_5475_1_94 p) ec83087_5475_1_169 → @Eq Real (ec83087_5475_1_94 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5475_1_81 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_172 ec83087_5475_1_169) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_374 p m ν j (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5475_1_81 p)) (ec83087_5475_1_94 p) ec83087_5475_1_172 ec83087_5475_1_169 (ec83087_5475_1_510 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_516 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) ec83087_5475_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5475_1_139 ec83087_5475_1_56) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_366 p m ν j ec83087_5475_1_56 ec83087_5475_1_13 (ec83087_5475_1_233 p) (ec83087_5475_1_512 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_517 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j) ec83087_5475_1_56 (ec83087_5475_1_233 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_367 p m ν j ec83087_5475_1_56 ec83087_5475_1_13 (ec83087_5475_1_233 p) (ec83087_5475_1_512 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_518 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5475_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5475_1_139 ec83087_5475_1_56) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_368 p m ν j ec83087_5475_1_56 ec83087_5475_1_13 (ec83087_5475_1_233 p) (ec83087_5475_1_512 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_519 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (ec83087_5475_1_109 p) ec83087_5475_1_157 → @Eq Real (ec83087_5475_1_109 p) (ec83087_5475_1_94 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_170 ec83087_5475_1_157) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_374 p m ν j (ec83087_5475_1_94 p) (ec83087_5475_1_109 p) ec83087_5475_1_170 ec83087_5475_1_157 (ec83087_5475_1_513 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_520 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_5475_1_13)) (Nat.mul (nat_lit 256) ec83087_5475_1_167) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_370 p m ν j ec83087_5475_1_13 ec83087_5475_1_167 (nat_lit 256) (ec83087_5475_1_518 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_521 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) ec83087_5475_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5475_1_139 ec83087_5475_1_53) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_366 p m ν j ec83087_5475_1_53 ec83087_5475_1_11 (ec83087_5475_1_220 p) (ec83087_5475_1_517 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_522 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j) ec83087_5475_1_53 (ec83087_5475_1_220 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_367 p m ν j ec83087_5475_1_53 ec83087_5475_1_11 (ec83087_5475_1_220 p) (ec83087_5475_1_517 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_523 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5475_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5475_1_139 ec83087_5475_1_53) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_368 p m ν j ec83087_5475_1_53 ec83087_5475_1_11 (ec83087_5475_1_220 p) (ec83087_5475_1_517 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_524 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @LE.le Real Real.instLE (ec83087_5475_1_99 p) (ec83087_5475_1_40 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_180 ec83087_5475_1_225) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_490 p m ν j (ec83087_5475_1_386 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_525 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_180 ec83087_5475_1_225) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_524 p m ν j (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_5475_1_90 p) (ec83087_5475_1_22 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1 (ec83087_5475_1_91 p).1)

omit fit hP hm hL in
private theorem ec83087_5475_1_526 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_5475_1_11)) (Nat.mul (nat_lit 10) ec83087_5475_1_161) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_370 p m ν j ec83087_5475_1_11 ec83087_5475_1_161 (nat_lit 10) (ec83087_5475_1_523 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_527 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec83087_5475_1_11) (Nat.mul (nat_lit 2) ec83087_5475_1_162) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_376 p m ν j ec83087_5475_1_11 ec83087_5475_1_162 (nat_lit 2) (ec83087_5475_1_521 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_528 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j) ec83087_5475_1_47 (ec83087_5475_1_160 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_367 p m ν j ec83087_5475_1_47 (ec83087_5475_1_109 p) (ec83087_5475_1_160 p) (ec83087_5475_1_522 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_529 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5475_1_109 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5475_1_139 ec83087_5475_1_47) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_368 p m ν j ec83087_5475_1_47 (ec83087_5475_1_109 p) (ec83087_5475_1_160 p) (ec83087_5475_1_522 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_530 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (ec83087_5475_1_109 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5475_1_139 ec83087_5475_1_47) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_366 p m ν j ec83087_5475_1_47 (ec83087_5475_1_109 p) (ec83087_5475_1_160 p) (ec83087_5475_1_522 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_531 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec83087_5475_1_82) ec83087_5475_1_156 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_5475_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec83087_5475_1_82) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_168 ec83087_5475_1_156) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_377 p m ν j (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_5475_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec83087_5475_1_82) ec83087_5475_1_168 ec83087_5475_1_156 (ec83087_5475_1_520 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_532 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.mul (Nat.succ (nat_lit 10993774100479999999)) ec83087_5475_1_279) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_373 p m ν j ec83087_5475_1_279 Bool.false (nat_lit 10993774100479999999) (ec83087_5475_1_525 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_533 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5475_1_121 p) (ec83087_5475_1_129 p)) (Nat.add ec83087_5475_1_204 ec83087_5475_1_205) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_437 p m ν j (ec83087_5475_1_431 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_534 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j) ec83087_5475_1_37 (ec83087_5475_1_118 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_367 p m ν j ec83087_5475_1_37 ec83087_5475_1_82 (ec83087_5475_1_118 p) (ec83087_5475_1_528 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_535 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5475_1_82) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5475_1_139 ec83087_5475_1_37) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_368 p m ν j ec83087_5475_1_37 ec83087_5475_1_82 (ec83087_5475_1_118 p) (ec83087_5475_1_528 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_536 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) ec83087_5475_1_82 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5475_1_139 ec83087_5475_1_37) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_366 p m ν j ec83087_5475_1_37 ec83087_5475_1_82 (ec83087_5475_1_118 p) (ec83087_5475_1_528 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_537 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_5475_1_109 p))) (Nat.mul (nat_lit 2) ec83087_5475_1_159) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_370 p m ν j (ec83087_5475_1_109 p) ec83087_5475_1_159 (nat_lit 2) (ec83087_5475_1_529 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_538 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) ec83087_5475_1_13 ec83087_5475_1_165 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5475_1_34 ec83087_5475_1_13) (Nat.add ec83087_5475_1_166 ec83087_5475_1_165) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_371 p m ν j ec83087_5475_1_34 ec83087_5475_1_13 ec83087_5475_1_166 ec83087_5475_1_165 (ec83087_5475_1_527 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_539 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5475_1_15) ec83087_5475_1_193 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5475_1_30 ec83087_5475_1_15)) (Nat.add ec83087_5475_1_164 ec83087_5475_1_193) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec83087_5475_1_364 p m ν j) ec83087_5475_1_30 ec83087_5475_1_15 ec83087_5475_1_164 ec83087_5475_1_193 (ec83087_5475_1_526 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_540 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (ec83087_5475_1_80 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5475_1_139 ec83087_5475_1_18) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_366 p m ν j ec83087_5475_1_18 (ec83087_5475_1_80 p) ec83087_5475_1_77 (ec83087_5475_1_534 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_541 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j) ec83087_5475_1_18 ec83087_5475_1_77 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_367 p m ν j ec83087_5475_1_18 (ec83087_5475_1_80 p) ec83087_5475_1_77 (ec83087_5475_1_534 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_542 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5475_1_80 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5475_1_139 ec83087_5475_1_18) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_368 p m ν j ec83087_5475_1_18 (ec83087_5475_1_80 p) ec83087_5475_1_77 (ec83087_5475_1_534 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_543 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_5475_1_82) (Nat.mul (nat_lit 100) ec83087_5475_1_154) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_379 p m ν j (nat_lit 100) (ec83087_5475_1_536 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_544 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec83087_5475_1_82) (Nat.mul (nat_lit 406) ec83087_5475_1_154) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_379 p m ν j (nat_lit 406) (ec83087_5475_1_536 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_545 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_5475_1_82)) (Nat.mul (nat_lit 594) ec83087_5475_1_153) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_370 p m ν j ec83087_5475_1_82 ec83087_5475_1_153 (nat_lit 594) (ec83087_5475_1_535 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_546 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) ec83087_5475_1_11 ec83087_5475_1_162 → @Eq Real ec83087_5475_1_11 ec83087_5475_1_82 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_153 ec83087_5475_1_162) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_374 p m ν j ec83087_5475_1_82 ec83087_5475_1_11 ec83087_5475_1_153 ec83087_5475_1_162 (ec83087_5475_1_535 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_547 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (ec83087_5475_1_125 p) ec83087_5475_1_228 → @Eq Real (ec83087_5475_1_125 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_5475_1_109 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_163 ec83087_5475_1_228) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_374 p m ν j (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_5475_1_109 p)) (ec83087_5475_1_125 p) ec83087_5475_1_163 ec83087_5475_1_228 (ec83087_5475_1_537 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_548 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5475_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5475_1_139 ec83087_5475_1_7) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_368 p m ν j ec83087_5475_1_7 ec83087_5475_1_16 ec83087_5475_1_50 (ec83087_5475_1_541 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_549 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) ec83087_5475_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5475_1_139 ec83087_5475_1_7) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_366 p m ν j ec83087_5475_1_7 ec83087_5475_1_16 ec83087_5475_1_50 (ec83087_5475_1_541 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_550 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j) ec83087_5475_1_7 ec83087_5475_1_50 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_367 p m ν j ec83087_5475_1_7 ec83087_5475_1_16 ec83087_5475_1_50 (ec83087_5475_1_541 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_551 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_5475_1_80 p))) (Nat.mul (nat_lit 65536) ec83087_5475_1_150) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_370 p m ν j (ec83087_5475_1_80 p) ec83087_5475_1_150 (nat_lit 65536) (ec83087_5475_1_542 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_552 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_295 ec83087_5475_1_298) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_457 p m ν j (ec83087_5475_1_425 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_553 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_5475_1_14) ec83087_5475_1_197 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_5475_1_82) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_5475_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_155 ec83087_5475_1_197) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_377 p m ν j (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_5475_1_82) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_5475_1_14) ec83087_5475_1_155 ec83087_5475_1_197 (ec83087_5475_1_545 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_554 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @LE.le Real Real.instLE ec83087_5475_1_111 (ec83087_5475_1_39 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_177 ec83087_5475_1_217) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_495 p m ν j (ec83087_5475_1_394 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_555 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) ec83087_5475_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5475_1_139 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_366 p m ν j (nat_lit 1) ec83087_5475_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 69267669445663338253178485716)) (ec83087_5475_1_550 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_556 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5475_1_28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5475_1_139 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_368 p m ν j (nat_lit 1) ec83087_5475_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 69267669445663338253178485716)) (ec83087_5475_1_550 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_557 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5475_1_34 ec83087_5475_1_13) ec83087_5475_1_241 → @Eq Real ec83087_5475_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5475_1_34 ec83087_5475_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_148 ec83087_5475_1_241) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_375 p m ν j ec83087_5475_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5475_1_34 ec83087_5475_1_13) ec83087_5475_1_148 ec83087_5475_1_241 (ec83087_5475_1_548 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_558 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5475_1_68 p) ec83087_5475_1_43) ec83087_5475_1_255 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_5475_1_80 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5475_1_68 p) ec83087_5475_1_43) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_152 ec83087_5475_1_255) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_372 p m ν j (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_5475_1_80 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5475_1_68 p) ec83087_5475_1_43) ec83087_5475_1_152 ec83087_5475_1_255 (ec83087_5475_1_551 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_559 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_177 ec83087_5475_1_217) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_554 p m ν j (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec83087_5475_1_108 (ec83087_5475_1_23 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 ec83087_5475_1_358)

omit fit hP hm hL in
private theorem ec83087_5475_1_560 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) ec83087_5475_1_320 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_330 ec83087_5475_1_320) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_369 p m ν j ec83087_5475_1_330 ec83087_5475_1_320 Bool.false Bool.false (ec83087_5475_1_552 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_561 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec83087_5475_1_28) (Nat.mul (nat_lit 1048576) ec83087_5475_1_143) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_376 p m ν j ec83087_5475_1_28 ec83087_5475_1_143 (nat_lit 1048576) (ec83087_5475_1_555 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_562 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec83087_5475_1_28)) (Nat.mul (nat_lit 69) ec83087_5475_1_142) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_370 p m ν j ec83087_5475_1_28 ec83087_5475_1_142 (nat_lit 69) (ec83087_5475_1_556 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_563 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.mul (Nat.succ (nat_lit 216146393834717183999974399)) ec83087_5475_1_276) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_373 p m ν j ec83087_5475_1_276 Bool.false (nat_lit 216146393834717183999974399) (ec83087_5475_1_559 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_564 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5475_1_28 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add (nat_lit 0) ec83087_5475_1_143) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_372 p m ν j OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5475_1_28 (nat_lit 0) ec83087_5475_1_143 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_5475_1_364 p m ν j)) (ec83087_5475_1_555 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_565 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add (nat_lit 0) ec83087_5475_1_143) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_564 p m ν j OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

omit fit hP hm hL in
private theorem ec83087_5475_1_566 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_5475_1_82) ec83087_5475_1_158 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec83087_5475_1_28) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_5475_1_82) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_146 ec83087_5475_1_158) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_372 p m ν j (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec83087_5475_1_28) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_5475_1_82) ec83087_5475_1_146 ec83087_5475_1_158 (ec83087_5475_1_562 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_567 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) ec83087_5475_1_281 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_278 ec83087_5475_1_281) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_369 p m ν j ec83087_5475_1_278 ec83087_5475_1_281 Bool.false Bool.false (ec83087_5475_1_563 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_568 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @Eq Real (ec83087_5475_1_125 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_5475_1_109 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_163 ec83087_5475_1_228) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_547 p m ν j (ec83087_5475_1_366 p m ν j ec83087_5475_1_137 (ec83087_5475_1_125 p) (ec83087_5475_1_360 p m ν j) (ec83087_5475_1_383 p m ν j))

omit fit hP hm hL in
private theorem ec83087_5475_1_569 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_163 ec83087_5475_1_228) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_568 p m ν j (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec83087_5475_1_105 p) ec83087_5475_1_25 ((by decide +kernel))).2.2.1

omit fit hP hm hL in
private theorem ec83087_5475_1_570 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5475_1_96 p) ec83087_5475_1_16) (Nat.add ec83087_5475_1_231 ec83087_5475_1_147) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_371 p m ν j (ec83087_5475_1_96 p) ec83087_5475_1_16 ec83087_5475_1_231 ec83087_5475_1_147 (ec83087_5475_1_366 p m ν j ec83087_5475_1_138 (ec83087_5475_1_96 p) (ec83087_5475_1_362 p m ν j) (ec83087_5475_1_365 p m ν j)) (ec83087_5475_1_549 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_571 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.mul (Nat.succ (nat_lit 4940419847938632391536841028)) ec83087_5475_1_145) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_373 p m ν j ec83087_5475_1_145 Bool.true (nat_lit 4940419847938632391536841028) (ec83087_5475_1_565 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_572 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.mul (Nat.succ (nat_lit 12799)) ec83087_5475_1_272) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_373 p m ν j ec83087_5475_1_272 Bool.false (nat_lit 12799) (ec83087_5475_1_569 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_573 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @Eq Real (ec83087_5475_1_62 m ν j) (ec83087_5475_1_57 m ν j) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_214 ec83087_5475_1_173) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_409 p m ν j (ec83087_5475_1_503 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_574 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_214 ec83087_5475_1_173) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_573 p m ν j (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec83087_5475_1_58 m ν j) (ec83087_5475_1_51 m ν j) (ec83087_5475_1_48 m ν j))

omit fit hP hm hL in
private theorem ec83087_5475_1_575 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @Eq Real ec83087_5475_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_5475_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_201 ec83087_5475_1_194) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_456 p m ν j (ec83087_5475_1_453 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_576 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_201 ec83087_5475_1_194) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_575 p m ν j (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel)))

omit fit hP hm hL in
private theorem ec83087_5475_1_577 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.mul (Nat.succ (nat_lit 12799)) ec83087_5475_1_271) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_373 p m ν j ec83087_5475_1_271 Bool.false (nat_lit 12799) (ec83087_5475_1_574 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_578 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.mul (Nat.succ (nat_lit 216146393834717183999974399)) ec83087_5475_1_275) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_373 p m ν j ec83087_5475_1_275 Bool.false (nat_lit 216146393834717183999974399) (ec83087_5475_1_576 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_579 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) ec83087_5475_1_291 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_273 ec83087_5475_1_291) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_369 p m ν j ec83087_5475_1_273 ec83087_5475_1_291 Bool.false Bool.false (ec83087_5475_1_577 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_580 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) ec83087_5475_1_258 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_277 ec83087_5475_1_258) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_369 p m ν j ec83087_5475_1_277 ec83087_5475_1_258 Bool.false Bool.false (ec83087_5475_1_578 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_581 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @LE.le Real Real.instLE (ec83087_5475_1_29 m) (ec83087_5475_1_202 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_176 ec83087_5475_1_198) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_504 p m ν j (ec83087_5475_1_441 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_582 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast m) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) → ∀ (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_176 ec83087_5475_1_198) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (hm : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast m) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_581 p m ν j (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_5475_1_9 m) (ec83087_5475_1_199 p) hm (ec83087_5475_1_116 m ν j))

omit fit hP hm hL in
private theorem ec83087_5475_1_583 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @LE.le Real Real.instLE (ec83087_5475_1_98 p) (ec83087_5475_1_10 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_184 ec83087_5475_1_187) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_481 p m ν j (ec83087_5475_1_464 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_584 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_184 ec83087_5475_1_187) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_583 p m ν j (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_5475_1_92 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2.1 (ec83087_5475_1_88 p).1)

omit fit hP hm hL in
private theorem ec83087_5475_1_585 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast m) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) → ∀ (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.mul (Nat.succ (nat_lit 12799)) ec83087_5475_1_265) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (hm : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast m) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_373 p m ν j ec83087_5475_1_265 Bool.false (nat_lit 12799) (ec83087_5475_1_582 p m ν hm j)

omit fit hP hm hL in
private theorem ec83087_5475_1_586 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.mul (Nat.succ (nat_lit 16775167999)) ec83087_5475_1_264) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_373 p m ν j ec83087_5475_1_264 Bool.false (nat_lit 16775167999) (ec83087_5475_1_584 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_587 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @Eq Real (ec83087_5475_1_98 p) (ec83087_5475_1_84 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_185 ec83087_5475_1_183) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_476 p m ν j (ec83087_5475_1_477 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_588 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_185 ec83087_5475_1_183) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_587 p m ν j (ec83087_5475_1_88 p).2

omit fit hP hm hL in
private theorem ec83087_5475_1_589 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @Eq Real ec83087_5475_1_111 ec83087_5475_1_12 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_191 ec83087_5475_1_178) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_462 p m ν j (ec83087_5475_1_493 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_590 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) ec83087_5475_1_287 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_267 ec83087_5475_1_287) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_369 p m ν j ec83087_5475_1_267 ec83087_5475_1_287 Bool.false Bool.true (ec83087_5475_1_586 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_591 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_191 ec83087_5475_1_178) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_589 p m ν j (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec83087_5475_1_108 Bool.false (nat_lit 10000000000) (nat_lit 1) ec83087_5475_1_102)

omit fit hP hm hL in
private theorem ec83087_5475_1_592 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.mul (Nat.succ (nat_lit 16775167999)) ec83087_5475_1_262) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_373 p m ν j ec83087_5475_1_262 Bool.false (nat_lit 16775167999) (ec83087_5475_1_588 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_593 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.mul (Nat.succ (nat_lit 216146393834717183999974399)) ec83087_5475_1_261) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_373 p m ν j ec83087_5475_1_261 Bool.false (nat_lit 216146393834717183999974399) (ec83087_5475_1_591 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_594 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) ec83087_5475_1_285 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_266 ec83087_5475_1_285) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_369 p m ν j ec83087_5475_1_266 ec83087_5475_1_285 Bool.false Bool.false (ec83087_5475_1_592 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_595 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) ec83087_5475_1_305 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_263 ec83087_5475_1_305) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_369 p m ν j ec83087_5475_1_263 ec83087_5475_1_305 Bool.false Bool.false (ec83087_5475_1_593 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_596 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5475_1_68 p) ec83087_5475_1_43) (Nat.add ec83087_5475_1_210 ec83087_5475_1_144) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_423 p m ν j (ec83087_5475_1_561 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_597 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @Eq Real (ec83087_5475_1_99 p) (ec83087_5475_1_87 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_181 ec83087_5475_1_179) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_486 p m ν j (ec83087_5475_1_487 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_598 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_181 ec83087_5475_1_179) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_597 p m ν j (ec83087_5475_1_91 p).2

omit fit hP hm hL in
private theorem ec83087_5475_1_599 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @Eq Real (ec83087_5475_1_202 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5475_1_121 p) (ec83087_5475_1_129 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_200 ec83087_5475_1_280) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_442 p m ν j (ec83087_5475_1_533 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_600 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast m) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) → ∀ (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_200 ec83087_5475_1_280) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (hm : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast m) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_599 p m ν j ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec83087_5475_1_119 p) (ec83087_5475_1_127 p)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5475_1_9 m) (ec83087_5475_1_199 p) (ec83087_5475_1_116 m ν j) hm))

omit fit hP hm hL in
private theorem ec83087_5475_1_601 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.mul (Nat.succ (nat_lit 10993774100479999999)) ec83087_5475_1_257) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_373 p m ν j ec83087_5475_1_257 Bool.false (nat_lit 10993774100479999999) (ec83087_5475_1_598 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_602 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_299 ec83087_5475_1_274) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_422 p m ν j (ec83087_5475_1_572 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_603 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast m) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) → ∀ (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.mul (Nat.succ (nat_lit 12799)) ec83087_5475_1_313) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (hm : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast m) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_373 p m ν j ec83087_5475_1_313 Bool.false (nat_lit 12799) (ec83087_5475_1_600 p m ν hm j)

omit fit hP hm hL in
private theorem ec83087_5475_1_604 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @Eq Real (ec83087_5475_1_81 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 80) (ec83087_5475_1_10 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_171 ec83087_5475_1_190) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_514 p m ν j (ec83087_5475_1_468 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_605 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_171 ec83087_5475_1_190) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_604 p m ν j (ec83087_5475_1_17 p ec83087_5475_1_24 ((by decide +kernel))).2.2.1

omit fit hP hm hL in
private theorem ec83087_5475_1_606 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5475_1_30 ec83087_5475_1_15)) (Nat.add ec83087_5475_1_164 ec83087_5475_1_193) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_539 p m ν j (ec83087_5475_1_452 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_607 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.mul (Nat.succ (nat_lit 25599)) ec83087_5475_1_256) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_373 p m ν j ec83087_5475_1_256 Bool.false (nat_lit 25599) (ec83087_5475_1_605 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_608 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) ec83087_5475_1_332 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_327 ec83087_5475_1_332) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_369 p m ν j ec83087_5475_1_327 ec83087_5475_1_332 Bool.false Bool.false (ec83087_5475_1_602 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_609 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast m) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) → ∀ (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) ec83087_5475_1_329 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_314 ec83087_5475_1_329) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (hm : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast m) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_369 p m ν j ec83087_5475_1_314 ec83087_5475_1_329 Bool.false Bool.true (ec83087_5475_1_603 p m ν hm j)

omit fit hP hm hL in
private theorem ec83087_5475_1_610 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) ec83087_5475_1_12 ec83087_5475_1_192 → @Eq Real ec83087_5475_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5475_1_30 ec83087_5475_1_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_253 ec83087_5475_1_192) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_374 p m ν j (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5475_1_30 ec83087_5475_1_15) ec83087_5475_1_12 ec83087_5475_1_253 ec83087_5475_1_192 (ec83087_5475_1_606 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_611 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_5475_1_82) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_5475_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_155 ec83087_5475_1_197) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_553 p m ν j (ec83087_5475_1_448 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_612 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_155 ec83087_5475_1_197) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_611 p m ν j (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

omit fit hP hm hL in
private theorem ec83087_5475_1_613 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.mul (Nat.succ (nat_lit 8443218509168639999998999)) ec83087_5475_1_254) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_373 p m ν j ec83087_5475_1_254 Bool.false (nat_lit 8443218509168639999998999) (ec83087_5475_1_612 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_614 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @Eq Real (ec83087_5475_1_121 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5475_1_96 p) ec83087_5475_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_203 ec83087_5475_1_270) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_438 p m ν j (ec83087_5475_1_570 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_615 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_203 ec83087_5475_1_270) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_614 p m ν j ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec83087_5475_1_119 p) (ec83087_5475_1_85 p) Bool.false (nat_lit 12) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec83087_5475_1_70 (ec83087_5475_1_85 p) Bool.false (nat_lit 12) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 12))) ((by decide +kernel))).1 ((ec83087_5475_1_61 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5475_1_108 (ec83087_5475_1_23 p) ec83087_5475_1_358 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1)))

omit fit hP hm hL in
private theorem ec83087_5475_1_616 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @LT.lt Real Real.instLT (ec83087_5475_1_57 m ν j) (ec83087_5475_1_29 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_174 ec83087_5475_1_175) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_506 p m ν j (ec83087_5475_1_497 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_617 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.mul (Nat.succ (nat_lit 12799)) ec83087_5475_1_310) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_373 p m ν j ec83087_5475_1_310 Bool.false (nat_lit 12799) (ec83087_5475_1_615 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_618 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @Eq Real (ec83087_5475_1_80 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec83087_5475_1_10 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_189 ec83087_5475_1_149) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_474 p m ν j (ec83087_5475_1_540 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_619 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_189 ec83087_5475_1_149) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_618 p m ν j (ec83087_5475_1_17 p ec83087_5475_1_21 ((by decide +kernel))).2.2.1

omit fit hP hm hL in
private theorem ec83087_5475_1_620 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.mul (Nat.succ (nat_lit 838860799)) ec83087_5475_1_249) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_373 p m ν j ec83087_5475_1_249 Bool.false (nat_lit 838860799) (ec83087_5475_1_619 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_621 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5475_1_84 p) ec83087_5475_1_43) (Nat.add ec83087_5475_1_186 ec83087_5475_1_144) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_475 p m ν j (ec83087_5475_1_561 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_622 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @Eq Real (ec83087_5475_1_94 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5475_1_81 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_172 ec83087_5475_1_169) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_515 p m ν j (ec83087_5475_1_511 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_623 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_172 ec83087_5475_1_169) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_622 p m ν j (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec83087_5475_1_71 p)).1

omit fit hP hm hL in
private theorem ec83087_5475_1_624 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.mul (Nat.succ (nat_lit 25599)) ec83087_5475_1_246) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_373 p m ν j ec83087_5475_1_246 Bool.false (nat_lit 25599) (ec83087_5475_1_623 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_625 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5475_1_87 p) ec83087_5475_1_43) (Nat.add ec83087_5475_1_182 ec83087_5475_1_144) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_485 p m ν j (ec83087_5475_1_561 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_626 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) ec83087_5475_1_260 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_248 ec83087_5475_1_260) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_369 p m ν j ec83087_5475_1_248 ec83087_5475_1_260 Bool.false Bool.false (ec83087_5475_1_624 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_627 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @Eq Real (ec83087_5475_1_109 p) (ec83087_5475_1_94 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_170 ec83087_5475_1_157) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_519 p m ν j (ec83087_5475_1_530 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_628 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_170 ec83087_5475_1_157) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_627 p m ν j (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec83087_5475_1_106 p) (ec83087_5475_1_83 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec83087_5475_1_106 p) (ec83087_5475_1_83 p) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec83087_5475_1_28 (ec83087_5475_1_83 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842)))

omit fit hP hm hL in
private theorem ec83087_5475_1_629 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5475_1_364 p m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5475_1_34 ec83087_5475_1_13) (Nat.add ec83087_5475_1_166 ec83087_5475_1_165) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_538 p m ν j (ec83087_5475_1_516 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_630 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.mul (Nat.succ (nat_lit 25599)) ec83087_5475_1_239) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_373 p m ν j ec83087_5475_1_239 Bool.false (nat_lit 25599) (ec83087_5475_1_628 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_631 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) ec83087_5475_1_237 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_243 ec83087_5475_1_237) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_369 p m ν j ec83087_5475_1_243 ec83087_5475_1_237 Bool.false Bool.false (ec83087_5475_1_630 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_632 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_273 ec83087_5475_1_291) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_579 p m ν j (ec83087_5475_1_480 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_633 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @Eq Real ec83087_5475_1_11 ec83087_5475_1_82 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_153 ec83087_5475_1_162) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_546 p m ν j (ec83087_5475_1_521 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_634 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_153 ec83087_5475_1_162) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_633 p m ν j (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

omit fit hP hm hL in
private theorem ec83087_5475_1_635 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_5475_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec83087_5475_1_82) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_168 ec83087_5475_1_156) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_531 p m ν j (ec83087_5475_1_544 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_636 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_168 ec83087_5475_1_156) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_635 p m ν j (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 3) (nat_lit 256) (nat_lit 405) (nat_lit 406) ((by decide +kernel)) ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_5475_1_637 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.mul (Nat.succ (nat_lit 2161463938347171839999718399)) ec83087_5475_1_236) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_373 p m ν j ec83087_5475_1_236 Bool.false (nat_lit 2161463938347171839999718399) (ec83087_5475_1_634 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_638 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.mul (Nat.succ (nat_lit 49)) ec83087_5475_1_238) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_373 p m ν j ec83087_5475_1_238 Bool.false (nat_lit 49) (ec83087_5475_1_636 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_639 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) ec83087_5475_1_151 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_242 ec83087_5475_1_151) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_369 p m ν j ec83087_5475_1_242 ec83087_5475_1_151 Bool.false Bool.true (ec83087_5475_1_638 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_640 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_5475_1_93 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5475_1_84 p) ec83087_5475_1_43) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_226 ec83087_5475_1_247) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_397 p m ν j (ec83087_5475_1_621 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_641 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_226 ec83087_5475_1_247) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_640 p m ν j ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec83087_5475_1_84 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec83087_5475_1_22 p) ec83087_5475_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 5000))).1)

omit fit hP hm hL in
private theorem ec83087_5475_1_642 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.mul (Nat.succ (nat_lit 16775167999)) ec83087_5475_1_307) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_373 p m ν j ec83087_5475_1_307 Bool.true (nat_lit 16775167999) (ec83087_5475_1_641 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_643 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_278 ec83087_5475_1_281) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_567 p m ν j (ec83087_5475_1_532 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_644 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec83087_5475_1_28) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_5475_1_82) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_146 ec83087_5475_1_158) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_566 p m ν j (ec83087_5475_1_543 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_645 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_146 ec83087_5475_1_158) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_644 p m ν j OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1

omit fit hP hm hL in
private theorem ec83087_5475_1_646 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.mul (Nat.succ (nat_lit 71767357327933439999991040)) ec83087_5475_1_234) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_373 p m ν j ec83087_5475_1_234 Bool.true (nat_lit 71767357327933439999991040) (ec83087_5475_1_645 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_647 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_5475_1_95 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5475_1_87 p) ec83087_5475_1_43) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_218 ec83087_5475_1_244) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_408 p m ν j (ec83087_5475_1_625 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_648 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_218 ec83087_5475_1_244) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_647 p m ν j ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec83087_5475_1_87 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec83087_5475_1_23 p) ec83087_5475_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 150))).1)

omit fit hP hm hL in
private theorem ec83087_5475_1_649 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) ec83087_5475_1_259 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_235 ec83087_5475_1_259) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_369 p m ν j ec83087_5475_1_235 ec83087_5475_1_259 Bool.true Bool.false (ec83087_5475_1_646 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_650 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.mul (Nat.succ (nat_lit 10993774100479999999)) ec83087_5475_1_304) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_373 p m ν j ec83087_5475_1_304 Bool.true (nat_lit 10993774100479999999) (ec83087_5475_1_648 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_651 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) ec83087_5475_1_308 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_306 ec83087_5475_1_308) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_369 p m ν j ec83087_5475_1_306 ec83087_5475_1_308 Bool.true Bool.true (ec83087_5475_1_650 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_652 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @Eq Real ec83087_5475_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5475_1_30 ec83087_5475_1_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_253 ec83087_5475_1_192) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_610 p m ν j (ec83087_5475_1_459 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_653 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_253 ec83087_5475_1_192) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_652 p m ν j (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel)))

omit fit hP hm hL in
private theorem ec83087_5475_1_654 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.mul (Nat.succ (nat_lit 216146393834717183999974399)) ec83087_5475_1_303) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_373 p m ν j ec83087_5475_1_303 Bool.false (nat_lit 216146393834717183999974399) (ec83087_5475_1_653 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_655 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_266 ec83087_5475_1_285) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_594 p m ν j (ec83087_5475_1_505 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_656 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) ec83087_5475_1_324 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_321 ec83087_5475_1_324) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_369 p m ν j ec83087_5475_1_321 ec83087_5475_1_324 Bool.false Bool.false (ec83087_5475_1_655 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_657 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_293 ec83087_5475_1_251) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_466 p m ν j (ec83087_5475_1_620 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_658 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_5475_1_80 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5475_1_68 p) ec83087_5475_1_43) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_152 ec83087_5475_1_255) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_558 p m ν j (ec83087_5475_1_596 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_659 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_152 ec83087_5475_1_255) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_658 p m ν j ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec83087_5475_1_68 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5475_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 10))).1)

omit fit hP hm hL in
private theorem ec83087_5475_1_660 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.mul (Nat.succ (nat_lit 12799)) ec83087_5475_1_300) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_373 p m ν j ec83087_5475_1_300 Bool.true (nat_lit 12799) (ec83087_5475_1_659 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_661 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) ec83087_5475_1_268 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_301 ec83087_5475_1_268) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_369 p m ν j ec83087_5475_1_301 ec83087_5475_1_268 Bool.true Bool.false (ec83087_5475_1_660 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_662 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_277 ec83087_5475_1_258) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_580 p m ν j (ec83087_5475_1_613 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_663 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) ec83087_5475_1_323 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_318 ec83087_5475_1_323) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_369 p m ν j ec83087_5475_1_318 ec83087_5475_1_323 Bool.false Bool.false (ec83087_5475_1_662 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_664 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @Eq Real ec83087_5475_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5475_1_34 ec83087_5475_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_148 ec83087_5475_1_241) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_557 p m ν j (ec83087_5475_1_629 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_665 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_148 ec83087_5475_1_241) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_664 p m ν j (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 12) (nat_lit 2) (nat_lit 2) (nat_lit 3) ((by decide +kernel)) ((by decide +kernel)))

omit fit hP hm hL in
private theorem ec83087_5475_1_666 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.mul (Nat.succ (nat_lit 12799)) ec83087_5475_1_283) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_373 p m ν j ec83087_5475_1_283 Bool.false (nat_lit 12799) (ec83087_5475_1_665 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_667 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) ec83087_5475_1_312 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_286 ec83087_5475_1_312) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_369 p m ν j ec83087_5475_1_286 ec83087_5475_1_312 Bool.false Bool.false (ec83087_5475_1_666 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_668 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_242 ec83087_5475_1_151) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_639 p m ν j (ec83087_5475_1_571 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_669 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) ec83087_5475_1_315 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_288 ec83087_5475_1_315) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_369 p m ν j ec83087_5475_1_288 ec83087_5475_1_315 Bool.true Bool.true (ec83087_5475_1_668 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_670 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_248 ec83087_5475_1_260) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_626 p m ν j (ec83087_5475_1_607 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_671 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_330 ec83087_5475_1_320) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_560 p m ν j (ec83087_5475_1_657 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_672 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) ec83087_5475_1_328 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_316 ec83087_5475_1_328) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_369 p m ν j ec83087_5475_1_316 ec83087_5475_1_328 Bool.false Bool.false (ec83087_5475_1_670 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_673 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) ec83087_5475_1_347 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_345 ec83087_5475_1_347) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_369 p m ν j ec83087_5475_1_345 ec83087_5475_1_347 Bool.false Bool.false (ec83087_5475_1_671 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_674 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_235 ec83087_5475_1_259) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_649 p m ν j (ec83087_5475_1_601 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_675 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_263 ec83087_5475_1_305) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_595 p m ν j (ec83087_5475_1_654 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_676 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_243 ec83087_5475_1_237) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_631 p m ν j (ec83087_5475_1_637 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_677 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast m) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) → ∀ (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_301 ec83087_5475_1_268) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (hm : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast m) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_661 p m ν j (ec83087_5475_1_585 p m ν hm j)

omit fit hP hm hL in
private theorem ec83087_5475_1_678 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast m) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) → ∀ (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) ec83087_5475_1_340 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_325 ec83087_5475_1_340) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (hm : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast m) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_369 p m ν j ec83087_5475_1_325 ec83087_5475_1_340 Bool.true Bool.true (ec83087_5475_1_677 p m ν hm j)

omit fit hP hm hL in
private theorem ec83087_5475_1_679 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_306 ec83087_5475_1_308) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_651 p m ν j (ec83087_5475_1_642 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_680 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_321 ec83087_5475_1_324) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_656 p m ν j (ec83087_5475_1_632 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_681 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_318 ec83087_5475_1_323) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_663 p m ν j (ec83087_5475_1_643 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_682 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_288 ec83087_5475_1_315) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_669 p m ν j (ec83087_5475_1_674 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_683 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_286 ec83087_5475_1_312) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_667 p m ν j (ec83087_5475_1_676 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_684 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) ec83087_5475_1_343 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_334 ec83087_5475_1_343) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_369 p m ν j ec83087_5475_1_334 ec83087_5475_1_343 Bool.true Bool.false (ec83087_5475_1_682 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_685 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_316 ec83087_5475_1_328) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_672 p m ν j (ec83087_5475_1_675 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_686 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) ec83087_5475_1_341 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_342 ec83087_5475_1_341) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_369 p m ν j ec83087_5475_1_342 ec83087_5475_1_341 Bool.false Bool.false (ec83087_5475_1_685 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_687 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_327 ec83087_5475_1_332) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_608 p m ν j (ec83087_5475_1_683 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_688 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_334 ec83087_5475_1_343) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_684 p m ν j (ec83087_5475_1_680 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_689 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) ec83087_5475_1_378 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_356 ec83087_5475_1_378) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_369 p m ν j ec83087_5475_1_356 ec83087_5475_1_378 Bool.true Bool.false (ec83087_5475_1_688 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_690 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_345 ec83087_5475_1_347) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_673 p m ν j (ec83087_5475_1_687 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_691 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_342 ec83087_5475_1_341) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_686 p m ν j (ec83087_5475_1_681 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_692 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) ec83087_5475_1_380 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_361 ec83087_5475_1_380) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_369 p m ν j ec83087_5475_1_361 ec83087_5475_1_380 Bool.false Bool.true (ec83087_5475_1_691 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_693 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_356 ec83087_5475_1_378) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_689 p m ν j (ec83087_5475_1_690 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_694 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) ec83087_5475_1_382 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add ec83087_5475_1_381 ec83087_5475_1_382) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_369 p m ν j ec83087_5475_1_381 ec83087_5475_1_382 Bool.true Bool.true (ec83087_5475_1_693 p m ν j)

omit fit hP hm hL in
private theorem ec83087_5475_1_696 :
    ∀ (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @Eq Real (@Int.cast Real Real.instIntCast (@Nat.cast Int instNatCastInt (ec83087_5475_1_42 m ν j))) (@Nat.cast Real Real.instNatCast (ec83087_5475_1_42 m ν j)) :=
  fun (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_48 m ν j

omit fit hP hm hL in
private theorem ec83087_5475_1_699 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_373 p m ν j

omit fit hP hm hL in
private theorem ec83087_5475_1_700 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5475_1_364 p m ν j) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_369 p m ν j

omit fit hP hm hL in
private theorem ec83087_5475_1_701 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), Not (@LE.le Real Real.instLE (ec83087_5475_1_66 m ν j) (ec83087_5475_1_76 p)) → @LT.lt Real Real.instLT (ec83087_5475_1_76 p) (ec83087_5475_1_698 m ν j) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (h : Not (@LE.le Real Real.instLE (ec83087_5475_1_66 m ν j) (ec83087_5475_1_76 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec83087_5475_1_698 m ν j) (ec83087_5475_1_76 p) h

omit fit hP hm hL in
private theorem ec83087_5475_1_702 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast m) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) → ∀ (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), Not (@LE.le Real Real.instLE (ec83087_5475_1_66 m ν j) (ec83087_5475_1_76 p)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (hm : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast m) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (h : Not (@LE.le Real Real.instLE (ec83087_5475_1_66 m ν j) (ec83087_5475_1_76 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j) (Nat.add ec83087_5475_1_381 ec83087_5475_1_382) (ec83087_5475_1_694 p m ν j (ec83087_5475_1_692 p m ν j (ec83087_5475_1_700 p m ν j ec83087_5475_1_348 ec83087_5475_1_352 Bool.true Bool.true (ec83087_5475_1_700 p m ν j ec83087_5475_1_322 ec83087_5475_1_335 Bool.true Bool.true (ec83087_5475_1_590 p m ν j (ec83087_5475_1_699 p m ν j ec83087_5475_1_284 Bool.true (nat_lit 12799) (ec83087_5475_1_494 p m ν j (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec83087_5475_1_76 p) (ec83087_5475_1_698 m ν j) (ec83087_5475_1_701 p m ν j h) (ec83087_5475_1_78 p))))) (ec83087_5475_1_679 p m ν j)) (ec83087_5475_1_678 p m ν hm j (ec83087_5475_1_609 p m ν hm j (ec83087_5475_1_700 p m ν j ec83087_5475_1_252 ec83087_5475_1_311 Bool.true Bool.false (ec83087_5475_1_699 p m ν j ec83087_5475_1_250 Bool.true (nat_lit 12799) (ec83087_5475_1_616 p m ν j (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec83087_5475_1_697 m ν j) (ec83087_5475_1_9 m) (ec83087_5475_1_67 m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5475_1_695 m ν j) (ec83087_5475_1_697 m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5475_1_698 m ν j) (ec83087_5475_1_695 m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5475_1_76 p) (ec83087_5475_1_698 m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5475_1_76 p) (ec83087_5475_1_78 p)) (ec83087_5475_1_701 p m ν j h)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_q842 (ec83087_5475_1_698 m ν j) (ec83087_5475_1_695 m ν j) ((ec83087_5475_1_65 m ν j).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5475_1_697 m ν j) (ec83087_5475_1_695 m ν j) (ec83087_5475_1_49 m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec83087_5475_1_695 m ν j) (ec83087_5475_1_697 m ν j) (ec83087_5475_1_696 m ν j)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_q842 (ec83087_5475_1_695 m ν j) (ec83087_5475_1_697 m ν j) (ec83087_5475_1_696 m ν j)))))) (ec83087_5475_1_617 p m ν j))))))) ((by decide +kernel))

omit fit hP hm hL in
private theorem ec83087_5791_1_5242 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2314 (ec83087_5791_1_5238 p m ν ℓ t) ec83087_5791_1_2314 (ec83087_5791_1_5238 p m ν ℓ t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2314 (ec83087_5791_1_5238 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5244 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599436872923200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2314 (ec83087_5791_1_5238 p m ν ℓ t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599436872923200) d x t_1) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2314 (ec83087_5791_1_5238 p m ν ℓ t) d t_1 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2314 (ec83087_5791_1_5238 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5245 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599436872923200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2314 (ec83087_5791_1_5238 p m ν ℓ t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599436872923200) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2314 (ec83087_5791_1_5238 p m ν ℓ t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2314 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2314 (ec83087_5791_1_5238 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5246 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599436872923200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2314 (ec83087_5791_1_5238 p m ν ℓ t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599436872923200) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2314 (ec83087_5791_1_5238 p m ν ℓ t)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2314 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2314 (ec83087_5791_1_5238 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5250 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5243 p m ν ℓ t) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5243 p m ν ℓ t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5791_1_5243 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5251 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5243 p m ν ℓ t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5243 p m ν ℓ t) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5243 p m ν ℓ t) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec83087_5791_1_5243 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5253 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5243 p m ν ℓ t) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5243 p m ν ℓ t) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5243 p m ν ℓ t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_5791_1_5243 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5377 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2314 (ec83087_5791_1_5238 p m ν ℓ t) ec83087_5791_1_2259 (ec83087_5791_1_5229 p m ν ℓ t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5244 p m ν ℓ t ec83087_5791_1_2259 (ec83087_5791_1_1308 p) (ec83087_5791_1_5229 p m ν ℓ t) (ec83087_5791_1_5242 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5444 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2314 (ec83087_5791_1_5238 p m ν ℓ t) ec83087_5791_1_2227 (ec83087_5791_1_5218 p m ν ℓ t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5244 p m ν ℓ t ec83087_5791_1_2227 (ec83087_5791_1_1601 p) (ec83087_5791_1_5218 p m ν ℓ t) (ec83087_5791_1_5377 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5576 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2314 (ec83087_5791_1_5238 p m ν ℓ t) ec83087_5791_1_2185 (ec83087_5791_1_5178 p m ν ℓ t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5244 p m ν ℓ t ec83087_5791_1_2185 (ec83087_5791_1_2219 m ν t) (ec83087_5791_1_5178 p m ν ℓ t) (ec83087_5791_1_5444 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5702 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2314 (ec83087_5791_1_5238 p m ν ℓ t) ec83087_5791_1_2139 (ec83087_5791_1_5170 p m ν ℓ t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5244 p m ν ℓ t ec83087_5791_1_2139 (ec83087_5791_1_2462 m ν t) (ec83087_5791_1_5170 p m ν ℓ t) (ec83087_5791_1_5576 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5854 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2314 (ec83087_5791_1_5238 p m ν ℓ t) ec83087_5791_1_2085 (ec83087_5791_1_5153 p m ν ℓ t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5244 p m ν ℓ t ec83087_5791_1_2085 (ec83087_5791_1_2393 m ν t) (ec83087_5791_1_5153 p m ν ℓ t) (ec83087_5791_1_5702 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5969 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2314 (ec83087_5791_1_5238 p m ν ℓ t) ec83087_5791_1_2036 (ec83087_5791_1_5146 p m ν ℓ t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5244 p m ν ℓ t ec83087_5791_1_2036 (ec83087_5791_1_362 p) (ec83087_5791_1_5146 p m ν ℓ t) (ec83087_5791_1_5854 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6109 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2314 (ec83087_5791_1_5238 p m ν ℓ t)) ec83087_5791_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2314 ec83087_5791_1_1997) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5246 p m ν ℓ t ec83087_5791_1_1997 ec83087_5791_1_153 (ec83087_5791_1_5136 p m ν ℓ t) (ec83087_5791_1_5969 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6110 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2314 (ec83087_5791_1_5238 p m ν ℓ t) ec83087_5791_1_1997 (ec83087_5791_1_5136 p m ν ℓ t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5244 p m ν ℓ t ec83087_5791_1_1997 ec83087_5791_1_153 (ec83087_5791_1_5136 p m ν ℓ t) (ec83087_5791_1_5969 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6254 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2314 (ec83087_5791_1_5238 p m ν ℓ t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5791_1_148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2314 ec83087_5791_1_1946) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5245 p m ν ℓ t ec83087_5791_1_1946 ec83087_5791_1_148 (ec83087_5791_1_5125 p m ν ℓ t) (ec83087_5791_1_6110 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6256 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2314 (ec83087_5791_1_5238 p m ν ℓ t) ec83087_5791_1_1946 (ec83087_5791_1_5125 p m ν ℓ t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5244 p m ν ℓ t ec83087_5791_1_1946 ec83087_5791_1_148 (ec83087_5791_1_5125 p m ν ℓ t) (ec83087_5791_1_6110 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6358 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5243 p m ν ℓ t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5791_1_270 ec83087_5791_1_153) ec83087_5791_1_3991 → @Eq Real ec83087_5791_1_148 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5791_1_270 ec83087_5791_1_153) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5243 p m ν ℓ t) (Nat.add ec83087_5791_1_3210 ec83087_5791_1_3991) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5251 p m ν ℓ t ec83087_5791_1_148 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5791_1_270 ec83087_5791_1_153) ec83087_5791_1_3210 ec83087_5791_1_3991 (ec83087_5791_1_6254 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6401 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2314 (ec83087_5791_1_5238 p m ν ℓ t) ec83087_5791_1_1893 (ec83087_5791_1_5121 p m ν ℓ t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5244 p m ν ℓ t ec83087_5791_1_1893 (ec83087_5791_1_262 m) (ec83087_5791_1_5121 p m ν ℓ t) (ec83087_5791_1_6256 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6524 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2314 (ec83087_5791_1_5238 p m ν ℓ t) ec83087_5791_1_1872 (ec83087_5791_1_5109 p m ν ℓ t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5244 p m ν ℓ t ec83087_5791_1_1872 (ec83087_5791_1_152 p) (ec83087_5791_1_5109 p m ν ℓ t) (ec83087_5791_1_6401 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6593 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2314 (ec83087_5791_1_5238 p m ν ℓ t) ec83087_5791_1_1829 (ec83087_5791_1_5082 p m ν ℓ t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5244 p m ν ℓ t ec83087_5791_1_1829 (ec83087_5791_1_1299 p) (ec83087_5791_1_5082 p m ν ℓ t) (ec83087_5791_1_6524 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6655 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2314 (ec83087_5791_1_5238 p m ν ℓ t) ec83087_5791_1_1773 (ec83087_5791_1_5070 p m ν ℓ t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5244 p m ν ℓ t ec83087_5791_1_1773 (ec83087_5791_1_157 p) (ec83087_5791_1_5070 p m ν ℓ t) (ec83087_5791_1_6593 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6750 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2314 (ec83087_5791_1_5238 p m ν ℓ t) ec83087_5791_1_1724 (ec83087_5791_1_5046 p m ν ℓ t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5244 p m ν ℓ t ec83087_5791_1_1724 (ec83087_5791_1_1304 p) (ec83087_5791_1_5046 p m ν ℓ t) (ec83087_5791_1_6655 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6819 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2314 (ec83087_5791_1_5238 p m ν ℓ t) ec83087_5791_1_1670 (ec83087_5791_1_4978 p m ν ℓ t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5244 p m ν ℓ t ec83087_5791_1_1670 (ec83087_5791_1_1315 p) (ec83087_5791_1_4978 p m ν ℓ t) (ec83087_5791_1_6750 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6903 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2314 (ec83087_5791_1_5238 p m ν ℓ t) ec83087_5791_1_1649 (ec83087_5791_1_4969 p m ν ℓ t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5244 p m ν ℓ t ec83087_5791_1_1649 (ec83087_5791_1_1417 p) (ec83087_5791_1_4969 p m ν ℓ t) (ec83087_5791_1_6819 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6954 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2314 (ec83087_5791_1_5238 p m ν ℓ t) ec83087_5791_1_1586 (ec83087_5791_1_4949 p m ν ℓ t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5244 p m ν ℓ t ec83087_5791_1_1586 (ec83087_5791_1_1316 p) (ec83087_5791_1_4949 p m ν ℓ t) (ec83087_5791_1_6903 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7009 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2314 (ec83087_5791_1_5238 p m ν ℓ t) ec83087_5791_1_1567 (ec83087_5791_1_4921 p m ν ℓ t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5244 p m ν ℓ t ec83087_5791_1_1567 (ec83087_5791_1_289 ν) (ec83087_5791_1_4921 p m ν ℓ t) (ec83087_5791_1_6954 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7069 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2314 (ec83087_5791_1_5238 p m ν ℓ t) ec83087_5791_1_1513 (ec83087_5791_1_4906 p m ν ℓ t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5244 p m ν ℓ t ec83087_5791_1_1513 (ec83087_5791_1_1418 p) (ec83087_5791_1_4906 p m ν ℓ t) (ec83087_5791_1_7009 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7132 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2314 (ec83087_5791_1_5238 p m ν ℓ t) ec83087_5791_1_1471 (ec83087_5791_1_4894 p m ν ℓ t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5244 p m ν ℓ t ec83087_5791_1_1471 (ec83087_5791_1_1578 m) (ec83087_5791_1_4894 p m ν ℓ t) (ec83087_5791_1_7069 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7200 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2314 (ec83087_5791_1_5238 p m ν ℓ t) ec83087_5791_1_1389 (ec83087_5791_1_4825 p m ν ℓ t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5244 p m ν ℓ t ec83087_5791_1_1389 (ec83087_5791_1_3738 p m ν ℓ t) (ec83087_5791_1_4825 p m ν ℓ t) (ec83087_5791_1_7132 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7241 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2314 (ec83087_5791_1_5238 p m ν ℓ t) ec83087_5791_1_1350 (ec83087_5791_1_4786 p m ν ℓ t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5244 p m ν ℓ t ec83087_5791_1_1350 (ec83087_5791_1_1534 p) (ec83087_5791_1_4786 p m ν ℓ t) (ec83087_5791_1_7200 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7282 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2314 (ec83087_5791_1_5238 p m ν ℓ t)) ec83087_5791_1_146 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2314 ec83087_5791_1_1302) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5246 p m ν ℓ t ec83087_5791_1_1302 ec83087_5791_1_146 (ec83087_5791_1_4768 p m ν ℓ t) (ec83087_5791_1_7241 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7314 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5243 p m ν ℓ t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec83087_5791_1_146) (Nat.mul (nat_lit 1) ec83087_5791_1_2798) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5250 p m ν ℓ t ec83087_5791_1_146 ec83087_5791_1_2798 (nat_lit 1) (ec83087_5791_1_7282 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7361 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5243 p m ν ℓ t) ec83087_5791_1_153 ec83087_5791_1_3234 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5243 p m ν ℓ t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5791_1_270 ec83087_5791_1_153) (Nat.add ec83087_5791_1_2827 ec83087_5791_1_3234) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5253 p m ν ℓ t ec83087_5791_1_270 ec83087_5791_1_153 ec83087_5791_1_2827 ec83087_5791_1_3234 (ec83087_5791_1_7314 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7821 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5243 p m ν ℓ t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5791_1_270 ec83087_5791_1_153) (Nat.add ec83087_5791_1_2827 ec83087_5791_1_3234) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_7361 p m ν ℓ t (ec83087_5791_1_6109 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8104 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @Eq Real ec83087_5791_1_148 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5791_1_270 ec83087_5791_1_153) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5243 p m ν ℓ t) (Nat.add ec83087_5791_1_3210 ec83087_5791_1_3991) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_6358 p m ν ℓ t (ec83087_5791_1_7821 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8105 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5243 p m ν ℓ t) (Nat.add ec83087_5791_1_3210 ec83087_5791_1_3991) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_8104 p m ν ℓ t (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) ((by decide +kernel)) ((by decide +kernel)))

omit fit hP hm hL in
private theorem ec83087_5850_1_7 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p)) (And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2

omit fit hP hm hL in
private theorem ec83087_5850_1_8 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (@LT.lt Real Real.instLT (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (OAI.NumberTheory.ABC.Effective.Params.X p)

omit fit hP hm hL in
private theorem ec83087_5850_1_12 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5850_1_7 p).1

omit fit hP hm hL in
private theorem ec83087_5850_1_19 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

omit fit hP hm hL in
private theorem ec83087_5850_1_43 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5850_1_25 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5850_1_25 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5850_1_25 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5850_1_25 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5850_1_25 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5850_1_25 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5850_1_25 p) → @LE.le Real Real.instLE (ec83087_5850_1_25 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5850_1_25 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec83087_5850_1_25 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_48 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec83087_5850_1_37 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec83087_5850_1_37 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec83087_5850_1_37

omit fit hP hm hL in
private theorem ec83087_5850_1_65 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5850_1_21)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5850_1_21)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5850_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5850_1_21) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5850_1_19 p ec83087_5850_1_21 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_5850_1_71 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5850_1_25 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5850_1_25 p) ec83087_5850_1_31)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5850_1_25 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5850_1_25 p) ec83087_5850_1_31)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5850_1_25 p) ec83087_5850_1_31)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5850_1_31 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5850_1_25 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5850_1_25 p) → @LE.le Real Real.instLE (ec83087_5850_1_25 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5850_1_25 p) ec83087_5850_1_31) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_43 p ec83087_5850_1_31 ((by decide +kernel))

omit fit hP hm hL in
private theorem ec83087_5850_1_72 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5850_1_25 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5850_1_25 p) ec83087_5850_1_31)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5850_1_25 p) ec83087_5850_1_31)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5850_1_31 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5850_1_25 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5850_1_25 p) → @LE.le Real Real.instLE (ec83087_5850_1_25 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5850_1_25 p) ec83087_5850_1_31) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5850_1_71 p).2

omit fit hP hm hL in
private theorem ec83087_5850_1_82 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec83087_5850_1_75 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5850_1_75 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5850_1_75 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_5850_1_75 p))) (And (@LT.lt Real Real.instLT (ec83087_5850_1_75 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec83087_5850_1_75 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5850_1_75 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_5850_1_75 p))) (@LE.le Real Real.instLE (ec83087_5850_1_75 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec83087_5850_1_75 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec83087_5850_1_75 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_83 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec83087_5850_1_79 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5850_1_79 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5850_1_79 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_5850_1_79 p))) (And (@LT.lt Real Real.instLT (ec83087_5850_1_79 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec83087_5850_1_79 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5850_1_79 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_5850_1_79 p))) (@LE.le Real Real.instLE (ec83087_5850_1_79 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec83087_5850_1_79 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec83087_5850_1_79 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_88 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5850_1_75 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_5850_1_75 p))) (And (@LT.lt Real Real.instLT (ec83087_5850_1_75 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec83087_5850_1_75 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5850_1_75 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_5850_1_75 p))) (@LE.le Real Real.instLE (ec83087_5850_1_75 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec83087_5850_1_75 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5850_1_82 p).2

omit fit hP hm hL in
private theorem ec83087_5850_1_95 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_5850_1_91 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_5850_1_91 p))) (ec83087_5850_1_91 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec83087_5850_1_91 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_97 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_5850_1_94 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_5850_1_94 p))) (ec83087_5850_1_94 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec83087_5850_1_94 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_101 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_5850_1_91 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5850_1_95 p).1

omit fit hP hm hL in
private theorem ec83087_5850_1_114 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec83087_5850_1_80 ec83087_5850_1_23) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec83087_5850_1_23) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec83087_5850_1_23) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec83087_5850_1_80 ec83087_5850_1_23 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

omit fit hP hm hL in
private theorem ec83087_5850_1_137 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec83087_5850_1_80 (ec83087_5850_1_89 p)) (ec83087_5850_1_89 p) Bool.false (nat_lit 10) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec83087_5850_1_80 (ec83087_5850_1_89 p) Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

omit fit hP hm hL in
private theorem ec83087_5850_1_148 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_5850_1_26 ec83087_5850_1_144 ec83087_5850_1_26 ec83087_5850_1_144 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec83087_5850_1_26 ec83087_5850_1_144

omit fit hP hm hL in
private theorem ec83087_5850_1_151 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_5850_1_26 ec83087_5850_1_144 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_5850_1_26 ec83087_5850_1_144) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5850_1_26 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec83087_5850_1_26 ec83087_5850_1_144

omit fit hP hm hL in
private theorem ec83087_5850_1_152 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_5850_1_26 ec83087_5850_1_144 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_5850_1_26 ec83087_5850_1_144) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5850_1_26 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec83087_5850_1_26 ec83087_5850_1_144

omit fit hP hm hL in
private theorem ec83087_5850_1_190 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5850_1_139 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5850_1_118 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5850_1_139 p) (ec83087_5850_1_118 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5850_1_139 p) → @LE.le Real Real.instLE (ec83087_5850_1_118 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5850_1_139 p) (ec83087_5850_1_118 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_5850_1_139 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5850_1_118 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5850_1_139 p) (ec83087_5850_1_118 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_5850_1_139 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec83087_5850_1_118 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5850_1_139 p) (ec83087_5850_1_118 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5850_1_139 p) → @LE.le Real Real.instLE (ec83087_5850_1_139 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5850_1_139 p) (ec83087_5850_1_118 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5850_1_118 p) → @LE.le Real Real.instLE (ec83087_5850_1_118 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5850_1_139 p) (ec83087_5850_1_118 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5850_1_139 p) (ec83087_5850_1_118 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5850_1_139 p) (ec83087_5850_1_118 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5850_1_139 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5850_1_118 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5850_1_139 p) (ec83087_5850_1_118 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5850_1_139 p) (ec83087_5850_1_118 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5850_1_139 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5850_1_118 p)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec83087_5850_1_139 p) (ec83087_5850_1_118 p)).2.2.2.2

omit fit hP hm hL in
private theorem ec83087_5850_1_193 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec83087_5850_1_20 (ec83087_5850_1_178 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec83087_5850_1_20 (ec83087_5850_1_178 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5850_1_20 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 44) ec83087_5850_1_20 (ec83087_5850_1_178 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_194 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec83087_5850_1_20 (ec83087_5850_1_178 p) ec83087_5850_1_20 (ec83087_5850_1_178 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 44) ec83087_5850_1_20 (ec83087_5850_1_178 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_195 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec83087_5850_1_20 (ec83087_5850_1_178 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec83087_5850_1_20 (ec83087_5850_1_178 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5850_1_20 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 44) ec83087_5850_1_20 (ec83087_5850_1_178 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_206 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec83087_5850_1_122 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec83087_5850_1_93 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec83087_5850_1_122 p) (ec83087_5850_1_93 p) Bool.false (nat_lit 1) (nat_lit 0) (ec83087_5850_1_48 (ec83087_5850_1_93 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842)

omit fit hP hm hL in
private theorem ec83087_5850_1_207 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec83087_5850_1_121 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec83087_5850_1_90 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec83087_5850_1_121 p) (ec83087_5850_1_90 p) Bool.false (nat_lit 1) (nat_lit 0) (ec83087_5850_1_48 (ec83087_5850_1_90 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842)

omit fit hP hm hL in
private theorem ec83087_5850_1_252 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5850_1_199 p) → @LE.le Real Real.instLE (ec83087_5850_1_130 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5850_1_199 p) (ec83087_5850_1_130 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_5850_1_199 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5850_1_130 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5850_1_199 p) (ec83087_5850_1_130 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_5850_1_199 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec83087_5850_1_130 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5850_1_199 p) (ec83087_5850_1_130 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5850_1_199 p) → @LE.le Real Real.instLE (ec83087_5850_1_199 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5850_1_199 p) (ec83087_5850_1_130 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5850_1_130 p) → @LE.le Real Real.instLE (ec83087_5850_1_130 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5850_1_199 p) (ec83087_5850_1_130 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5850_1_199 p) (ec83087_5850_1_130 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5850_1_199 p) (ec83087_5850_1_130 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5850_1_199 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5850_1_130 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5850_1_199 p) (ec83087_5850_1_130 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5850_1_199 p) (ec83087_5850_1_130 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5850_1_199 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5850_1_130 p))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec83087_5850_1_199 p) (ec83087_5850_1_130 p)).2.2.2.2.2

omit fit hP hm hL in
private theorem ec83087_5850_1_253 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (ec83087_5850_1_199 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5850_1_130 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5850_1_199 p) (ec83087_5850_1_130 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_5850_1_199 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec83087_5850_1_130 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5850_1_199 p) (ec83087_5850_1_130 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5850_1_199 p) → @LE.le Real Real.instLE (ec83087_5850_1_199 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5850_1_199 p) (ec83087_5850_1_130 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5850_1_130 p) → @LE.le Real Real.instLE (ec83087_5850_1_130 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5850_1_199 p) (ec83087_5850_1_130 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5850_1_199 p) (ec83087_5850_1_130 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5850_1_199 p) (ec83087_5850_1_130 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5850_1_199 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5850_1_130 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5850_1_199 p) (ec83087_5850_1_130 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5850_1_199 p) (ec83087_5850_1_130 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5850_1_199 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5850_1_130 p)))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5850_1_252 p).2

omit fit hP hm hL in
private theorem ec83087_5850_1_260 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_5850_1_90 p) (ec83087_5850_1_121 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec83087_5850_1_121 p) (ec83087_5850_1_90 p) (ec83087_5850_1_207 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_273 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_5850_1_26 ec83087_5850_1_144 ec83087_5850_1_3 ec83087_5850_1_61 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec83087_5850_1_26 ec83087_5850_1_144 ec83087_5850_1_3 ec83087_5850_1_124 ec83087_5850_1_61 ec83087_5850_1_148

omit fit hP hm hL in
private theorem ec83087_5850_1_321 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec83087_5850_1_20 (ec83087_5850_1_178 p) ec83087_5850_1_0 (ec83087_5850_1_112 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 44) ec83087_5850_1_20 (ec83087_5850_1_178 p) ec83087_5850_1_0 (ec83087_5850_1_139 p) (ec83087_5850_1_112 p) (ec83087_5850_1_194 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_380 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5850_1_124 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec83087_5850_1_26 ec83087_5850_1_144 (Nat.add ec83087_5850_1_64 ec83087_5850_1_76) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5850_1_124 (nat_lit 0) (ec83087_5850_1_35 ec83087_5850_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec83087_5850_1_150) (ec83087_5850_1_152 ec83087_5850_1_3 ec83087_5850_1_124 ec83087_5850_1_61 ec83087_5850_1_148) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_5850_1_150 ec83087_5850_1_64 ec83087_5850_1_76 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_5850_1_150 ec83087_5850_1_52 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_5850_1_150 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5850_1_37 (nat_lit 0) ec83087_5850_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec83087_5850_1_150) (ec83087_5850_1_151 (nat_lit 1) ec83087_5850_1_37 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec83087_5850_1_273) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_5850_1_150 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec83087_5850_1_37) ec83087_5850_1_124 ec83087_5850_1_51 ec83087_5850_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_5850_1_150 ec83087_5850_1_37 ec83087_5850_1_40 (nat_lit 10000000000) (ec83087_5850_1_152 (nat_lit 1) ec83087_5850_1_37 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec83087_5850_1_273)) (ec83087_5850_1_151 ec83087_5850_1_3 ec83087_5850_1_124 ec83087_5850_1_61 ec83087_5850_1_148) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec83087_5850_1_124 ec83087_5850_1_37 Bool.false (nat_lit 10000000000) (nat_lit 0) ec83087_5850_1_114)))

omit fit hP hm hL in
private theorem ec83087_5850_1_387 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21141395875248239995404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21141395875248239995404) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_388 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21141395875248239995404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21141395875248239995404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5850_1_155 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_389 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p) ec83087_5850_1_155 (ec83087_5850_1_386 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_390 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21141395875248239995404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21141395875248239995404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5850_1_155 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_392 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_5850_1_391 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_393 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5850_1_391 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_394 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5850_1_391 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_395 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5850_1_391 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_396 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec83087_5850_1_391 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_397 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_5850_1_391 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_398 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec83087_5850_1_391 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_399 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_5850_1_391 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_400 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5850_1_391 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_401 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5850_1_391 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_405 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p) ec83087_5850_1_154 (ec83087_5850_1_385 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_387 p ec83087_5850_1_154 (ec83087_5850_1_129 p) (ec83087_5850_1_385 p) (ec83087_5850_1_389 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_406 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p) ec83087_5850_1_153 (ec83087_5850_1_383 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_387 p ec83087_5850_1_153 (ec83087_5850_1_125 p) (ec83087_5850_1_383 p) (ec83087_5850_1_405 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_407 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (ec83087_5850_1_104 p) ec83087_5850_1_171 → @Eq Real (ec83087_5850_1_125 p) (ec83087_5850_1_104 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_248 ec83087_5850_1_171) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_398 p (ec83087_5850_1_125 p) (ec83087_5850_1_104 p) ec83087_5850_1_248 ec83087_5850_1_171 (ec83087_5850_1_388 p ec83087_5850_1_153 (ec83087_5850_1_125 p) (ec83087_5850_1_383 p) (ec83087_5850_1_405 p))

omit fit hP hm hL in
private theorem ec83087_5850_1_408 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p) ec83087_5850_1_149 (ec83087_5850_1_382 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_387 p ec83087_5850_1_149 (ec83087_5850_1_141 p) (ec83087_5850_1_382 p) (ec83087_5850_1_406 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_409 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5850_1_141 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5850_1_155 ec83087_5850_1_149) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_388 p ec83087_5850_1_149 (ec83087_5850_1_141 p) (ec83087_5850_1_382 p) (ec83087_5850_1_406 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_410 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (ec83087_5850_1_141 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5850_1_155 ec83087_5850_1_149) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_390 p ec83087_5850_1_149 (ec83087_5850_1_141 p) (ec83087_5850_1_382 p) (ec83087_5850_1_406 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_411 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (ec83087_5850_1_125 p) ec83087_5850_1_249 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5850_1_141 p) (ec83087_5850_1_125 p)) (Nat.add ec83087_5850_1_246 ec83087_5850_1_249) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_399 p (ec83087_5850_1_141 p) (ec83087_5850_1_125 p) ec83087_5850_1_246 ec83087_5850_1_249 (ec83087_5850_1_410 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_412 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5850_1_102 p) ec83087_5850_1_14) ec83087_5850_1_257 → @Eq Real (ec83087_5850_1_141 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5850_1_102 p) ec83087_5850_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_247 ec83087_5850_1_257) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_398 p (ec83087_5850_1_141 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5850_1_102 p) ec83087_5850_1_14) ec83087_5850_1_247 ec83087_5850_1_257 (ec83087_5850_1_409 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_413 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5850_1_84 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5850_1_155 ec83087_5850_1_147) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_388 p ec83087_5850_1_147 (ec83087_5850_1_84 p) (ec83087_5850_1_379 p) (ec83087_5850_1_408 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_414 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (ec83087_5850_1_84 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5850_1_155 ec83087_5850_1_147) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_390 p ec83087_5850_1_147 (ec83087_5850_1_84 p) (ec83087_5850_1_379 p) (ec83087_5850_1_408 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_415 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p) ec83087_5850_1_147 (ec83087_5850_1_379 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_387 p ec83087_5850_1_147 (ec83087_5850_1_84 p) (ec83087_5850_1_379 p) (ec83087_5850_1_408 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_416 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5850_1_84 p))) ec83087_5850_1_244 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_396 p (ec83087_5850_1_84 p) ec83087_5850_1_244 (ec83087_5850_1_414 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_417 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) (ec83087_5850_1_16 p)) ec83087_5850_1_214 → @Eq Real (ec83087_5850_1_84 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) (ec83087_5850_1_16 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_245 ec83087_5850_1_214) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_398 p (ec83087_5850_1_84 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) (ec83087_5850_1_16 p)) ec83087_5850_1_245 ec83087_5850_1_214 (ec83087_5850_1_413 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_418 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5850_1_103 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5850_1_155 ec83087_5850_1_146) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_388 p ec83087_5850_1_146 (ec83087_5850_1_103 p) (ec83087_5850_1_376 p) (ec83087_5850_1_415 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_419 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (ec83087_5850_1_103 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5850_1_155 ec83087_5850_1_146) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_390 p ec83087_5850_1_146 (ec83087_5850_1_103 p) (ec83087_5850_1_376 p) (ec83087_5850_1_415 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_420 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p) ec83087_5850_1_146 (ec83087_5850_1_376 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_387 p ec83087_5850_1_146 (ec83087_5850_1_103 p) (ec83087_5850_1_376 p) (ec83087_5850_1_415 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_421 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (ec83087_5850_1_103 p) ec83087_5850_1_241 → @Eq Real (ec83087_5850_1_103 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5850_1_84 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_244 ec83087_5850_1_241) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_397 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5850_1_84 p)) (ec83087_5850_1_103 p) ec83087_5850_1_244 ec83087_5850_1_241 (ec83087_5850_1_416 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_422 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (ec83087_5850_1_126 p) ec83087_5850_1_217 → @Eq Real (ec83087_5850_1_126 p) (ec83087_5850_1_103 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_242 ec83087_5850_1_217) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_397 p (ec83087_5850_1_103 p) (ec83087_5850_1_126 p) ec83087_5850_1_242 ec83087_5850_1_217 (ec83087_5850_1_418 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_423 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p) ec83087_5850_1_145 (ec83087_5850_1_375 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_387 p ec83087_5850_1_145 (ec83087_5850_1_45 p) (ec83087_5850_1_375 p) (ec83087_5850_1_420 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_424 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5850_1_45 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5850_1_155 ec83087_5850_1_145) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_388 p ec83087_5850_1_145 (ec83087_5850_1_45 p) (ec83087_5850_1_375 p) (ec83087_5850_1_420 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_425 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (ec83087_5850_1_45 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5850_1_155 ec83087_5850_1_145) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_390 p ec83087_5850_1_145 (ec83087_5850_1_45 p) (ec83087_5850_1_375 p) (ec83087_5850_1_420 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_426 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5850_1_141 p) (ec83087_5850_1_125 p)) (Nat.add ec83087_5850_1_246 ec83087_5850_1_249) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_411 p (ec83087_5850_1_390 p ec83087_5850_1_153 (ec83087_5850_1_125 p) (ec83087_5850_1_383 p) (ec83087_5850_1_405 p))

omit fit hP hm hL in
private theorem ec83087_5850_1_427 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec83087_5850_1_45 p))) (Nat.mul (nat_lit 10000) ec83087_5850_1_238) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_395 p (ec83087_5850_1_45 p) ec83087_5850_1_238 (nat_lit 10000) (ec83087_5850_1_424 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_428 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (ec83087_5850_1_106 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5850_1_155 ec83087_5850_1_142) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_390 p ec83087_5850_1_142 (ec83087_5850_1_106 p) (ec83087_5850_1_374 p) (ec83087_5850_1_423 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_429 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5850_1_106 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5850_1_155 ec83087_5850_1_142) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_388 p ec83087_5850_1_142 (ec83087_5850_1_106 p) (ec83087_5850_1_374 p) (ec83087_5850_1_423 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_430 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p) ec83087_5850_1_142 (ec83087_5850_1_374 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_387 p ec83087_5850_1_142 (ec83087_5850_1_106 p) (ec83087_5850_1_374 p) (ec83087_5850_1_423 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_431 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (ec83087_5850_1_106 p) ec83087_5850_1_235 → @Eq Real (ec83087_5850_1_106 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec83087_5850_1_45 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_243 ec83087_5850_1_235) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_397 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec83087_5850_1_45 p)) (ec83087_5850_1_106 p) ec83087_5850_1_243 ec83087_5850_1_235 (ec83087_5850_1_427 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_432 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_5850_1_106 p))) (Nat.mul (nat_lit 65536) ec83087_5850_1_234) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_395 p (ec83087_5850_1_106 p) ec83087_5850_1_234 (nat_lit 65536) (ec83087_5850_1_429 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_433 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5850_1_42 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5850_1_155 ec83087_5850_1_140) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_388 p ec83087_5850_1_140 (ec83087_5850_1_42 p) (ec83087_5850_1_373 p) (ec83087_5850_1_430 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_434 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (ec83087_5850_1_42 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5850_1_155 ec83087_5850_1_140) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_390 p ec83087_5850_1_140 (ec83087_5850_1_42 p) (ec83087_5850_1_373 p) (ec83087_5850_1_430 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_435 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p) ec83087_5850_1_140 (ec83087_5850_1_373 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_387 p ec83087_5850_1_140 (ec83087_5850_1_42 p) (ec83087_5850_1_373 p) (ec83087_5850_1_430 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_436 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5850_1_91 p) ec83087_5850_1_50) ec83087_5850_1_270 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_5850_1_106 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5850_1_91 p) ec83087_5850_1_50) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_240 ec83087_5850_1_270) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_401 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_5850_1_106 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5850_1_91 p) ec83087_5850_1_50) ec83087_5850_1_240 ec83087_5850_1_270 (ec83087_5850_1_432 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_437 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec83087_5850_1_42 p))) (Nat.mul (nat_lit 300) ec83087_5850_1_232) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_395 p (ec83087_5850_1_42 p) ec83087_5850_1_232 (nat_lit 300) (ec83087_5850_1_433 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_438 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec83087_5850_1_42 p)) (Nat.mul (nat_lit 3) ec83087_5850_1_230) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_394 p (ec83087_5850_1_42 p) ec83087_5850_1_230 (nat_lit 3) (ec83087_5850_1_434 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_439 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5850_1_105 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5850_1_155 ec83087_5850_1_138) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_388 p ec83087_5850_1_138 (ec83087_5850_1_105 p) (ec83087_5850_1_372 p) (ec83087_5850_1_435 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_440 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p) ec83087_5850_1_138 (ec83087_5850_1_372 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_387 p ec83087_5850_1_138 (ec83087_5850_1_105 p) (ec83087_5850_1_372 p) (ec83087_5850_1_435 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_441 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (ec83087_5850_1_105 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5850_1_155 ec83087_5850_1_138) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_390 p ec83087_5850_1_138 (ec83087_5850_1_105 p) (ec83087_5850_1_372 p) (ec83087_5850_1_435 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_442 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (ec83087_5850_1_105 p) ec83087_5850_1_229 → @Eq Real (ec83087_5850_1_105 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec83087_5850_1_42 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_237 ec83087_5850_1_229) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_397 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec83087_5850_1_42 p)) (ec83087_5850_1_105 p) ec83087_5850_1_237 ec83087_5850_1_229 (ec83087_5850_1_437 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_443 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_5850_1_105 p))) (Nat.mul (nat_lit 65536) ec83087_5850_1_228) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_395 p (ec83087_5850_1_105 p) ec83087_5850_1_228 (nat_lit 65536) (ec83087_5850_1_439 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_444 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (ec83087_5850_1_133 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5850_1_155 ec83087_5850_1_136) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_390 p ec83087_5850_1_136 (ec83087_5850_1_133 p) (ec83087_5850_1_371 p) (ec83087_5850_1_440 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_445 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p) ec83087_5850_1_136 (ec83087_5850_1_371 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_387 p ec83087_5850_1_136 (ec83087_5850_1_133 p) (ec83087_5850_1_371 p) (ec83087_5850_1_440 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_446 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5850_1_133 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5850_1_155 ec83087_5850_1_136) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_388 p ec83087_5850_1_136 (ec83087_5850_1_133 p) (ec83087_5850_1_371 p) (ec83087_5850_1_440 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_447 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5850_1_94 p) ec83087_5850_1_50) ec83087_5850_1_266 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_5850_1_105 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5850_1_94 p) ec83087_5850_1_50) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_231 ec83087_5850_1_266) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_401 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_5850_1_105 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5850_1_94 p) ec83087_5850_1_50) ec83087_5850_1_231 ec83087_5850_1_266 (ec83087_5850_1_443 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_448 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5850_1_129 p)) ec83087_5850_1_251 → @Eq Real (ec83087_5850_1_133 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5850_1_129 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_227 ec83087_5850_1_251) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_398 p (ec83087_5850_1_133 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5850_1_129 p)) ec83087_5850_1_227 ec83087_5850_1_251 (ec83087_5850_1_446 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_449 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p) ec83087_5850_1_135 (ec83087_5850_1_370 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_387 p ec83087_5850_1_135 ec83087_5850_1_18 (ec83087_5850_1_370 p) (ec83087_5850_1_445 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_450 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5850_1_18) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5850_1_155 ec83087_5850_1_135) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_388 p ec83087_5850_1_135 ec83087_5850_1_18 (ec83087_5850_1_370 p) (ec83087_5850_1_445 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_451 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) ec83087_5850_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5850_1_155 ec83087_5850_1_135) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_390 p ec83087_5850_1_135 ec83087_5850_1_18 (ec83087_5850_1_370 p) (ec83087_5850_1_445 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_452 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_5850_1_103 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5850_1_84 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_244 ec83087_5850_1_241) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_421 p (ec83087_5850_1_419 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_453 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_244 ec83087_5850_1_241) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_452 p (ec83087_5850_1_82 p).1

omit fit hP hm hL in
private theorem ec83087_5850_1_454 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p) ec83087_5850_1_134 (ec83087_5850_1_367 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_387 p ec83087_5850_1_134 (ec83087_5850_1_201 p) (ec83087_5850_1_367 p) (ec83087_5850_1_449 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_455 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5850_1_201 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5850_1_155 ec83087_5850_1_134) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_388 p ec83087_5850_1_134 (ec83087_5850_1_201 p) (ec83087_5850_1_367 p) (ec83087_5850_1_449 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_456 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (ec83087_5850_1_201 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5850_1_155 ec83087_5850_1_134) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_390 p ec83087_5850_1_134 (ec83087_5850_1_201 p) (ec83087_5850_1_367 p) (ec83087_5850_1_449 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_457 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.mul (Nat.succ (nat_lit 511)) ec83087_5850_1_319) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_400 p ec83087_5850_1_319 Bool.false (nat_lit 511) (ec83087_5850_1_453 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_458 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_5850_1_133 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5850_1_129 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_227 ec83087_5850_1_251) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_448 p (ec83087_5850_1_388 p ec83087_5850_1_154 (ec83087_5850_1_129 p) (ec83087_5850_1_385 p) (ec83087_5850_1_389 p))

omit fit hP hm hL in
private theorem ec83087_5850_1_459 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_227 ec83087_5850_1_251) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_458 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec83087_5850_1_119 p)).1

omit fit hP hm hL in
private theorem ec83087_5850_1_460 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (ec83087_5850_1_133 p) ec83087_5850_1_226 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5850_1_201 p) (ec83087_5850_1_133 p)) (Nat.add ec83087_5850_1_223 ec83087_5850_1_226) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_399 p (ec83087_5850_1_201 p) (ec83087_5850_1_133 p) ec83087_5850_1_223 ec83087_5850_1_226 (ec83087_5850_1_456 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_461 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5850_1_141 p) (ec83087_5850_1_125 p)) ec83087_5850_1_322 → @Eq Real (ec83087_5850_1_201 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5850_1_141 p) (ec83087_5850_1_125 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_222 ec83087_5850_1_322) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_398 p (ec83087_5850_1_201 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5850_1_141 p) (ec83087_5850_1_125 p)) ec83087_5850_1_222 ec83087_5850_1_322 (ec83087_5850_1_455 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_462 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (ec83087_5850_1_256 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5850_1_155 ec83087_5850_1_131) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_390 p ec83087_5850_1_131 (ec83087_5850_1_256 p) (ec83087_5850_1_361 p) (ec83087_5850_1_454 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_463 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5850_1_256 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5850_1_155 ec83087_5850_1_131) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_388 p ec83087_5850_1_131 (ec83087_5850_1_256 p) (ec83087_5850_1_361 p) (ec83087_5850_1_454 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_464 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p) ec83087_5850_1_131 (ec83087_5850_1_361 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_387 p ec83087_5850_1_131 (ec83087_5850_1_256 p) (ec83087_5850_1_361 p) (ec83087_5850_1_454 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_465 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.mul (Nat.succ (nat_lit 511)) ec83087_5850_1_315) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_400 p ec83087_5850_1_315 Bool.false (nat_lit 511) (ec83087_5850_1_459 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_466 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5850_1_201 p) (ec83087_5850_1_133 p)) ec83087_5850_1_305 → @Eq Real (ec83087_5850_1_256 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5850_1_201 p) (ec83087_5850_1_133 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_221 ec83087_5850_1_305) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_398 p (ec83087_5850_1_256 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5850_1_201 p) (ec83087_5850_1_133 p)) ec83087_5850_1_221 ec83087_5850_1_305 (ec83087_5850_1_463 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_467 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) ec83087_5850_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5850_1_155 ec83087_5850_1_127) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_390 p ec83087_5850_1_127 ec83087_5850_1_15 (ec83087_5850_1_360 p) (ec83087_5850_1_464 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_468 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5850_1_15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5850_1_155 ec83087_5850_1_127) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_388 p ec83087_5850_1_127 ec83087_5850_1_15 (ec83087_5850_1_360 p) (ec83087_5850_1_464 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_469 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p) ec83087_5850_1_127 (ec83087_5850_1_360 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_387 p ec83087_5850_1_127 ec83087_5850_1_15 (ec83087_5850_1_360 p) (ec83087_5850_1_464 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_470 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) ec83087_5850_1_308 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_318 ec83087_5850_1_308) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_393 p ec83087_5850_1_318 ec83087_5850_1_308 Bool.false Bool.false (ec83087_5850_1_465 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_471 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) ec83087_5850_1_128 ec83087_5850_1_212 → @Eq Real ec83087_5850_1_128 ec83087_5850_1_15 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_219 ec83087_5850_1_212) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_397 p ec83087_5850_1_15 ec83087_5850_1_128 ec83087_5850_1_219 ec83087_5850_1_212 (ec83087_5850_1_468 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_472 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p) ec83087_5850_1_120 (ec83087_5850_1_357 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_387 p ec83087_5850_1_120 (ec83087_5850_1_126 p) (ec83087_5850_1_357 p) (ec83087_5850_1_469 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_473 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (ec83087_5850_1_126 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5850_1_155 ec83087_5850_1_120) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_390 p ec83087_5850_1_120 (ec83087_5850_1_126 p) (ec83087_5850_1_357 p) (ec83087_5850_1_469 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_474 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5850_1_126 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5850_1_155 ec83087_5850_1_120) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_388 p ec83087_5850_1_120 (ec83087_5850_1_126 p) (ec83087_5850_1_357 p) (ec83087_5850_1_469 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_475 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (ec83087_5850_1_256 p) ec83087_5850_1_220 → @LT.lt Real Real.instLT (ec83087_5850_1_126 p) (ec83087_5850_1_256 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_216 ec83087_5850_1_220) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_401 p (ec83087_5850_1_126 p) (ec83087_5850_1_256 p) ec83087_5850_1_216 ec83087_5850_1_220 (ec83087_5850_1_474 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_476 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) ec83087_5850_1_128 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5850_1_155 ec83087_5850_1_116) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_390 p ec83087_5850_1_116 ec83087_5850_1_128 (ec83087_5850_1_355 p) (ec83087_5850_1_472 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_477 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5850_1_128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5850_1_155 ec83087_5850_1_116) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_388 p ec83087_5850_1_116 ec83087_5850_1_128 (ec83087_5850_1_355 p) (ec83087_5850_1_472 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_478 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p) ec83087_5850_1_116 (ec83087_5850_1_355 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_387 p ec83087_5850_1_116 ec83087_5850_1_128 (ec83087_5850_1_355 p) (ec83087_5850_1_472 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_479 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_5850_1_106 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec83087_5850_1_45 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_243 ec83087_5850_1_235) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_431 p (ec83087_5850_1_428 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_480 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_243 ec83087_5850_1_235) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_479 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec83087_5850_1_28 p) ec83087_5850_1_22 ((by decide +kernel))).2.2.1

omit fit hP hm hL in
private theorem ec83087_5850_1_481 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (ec83087_5850_1_42 p) ec83087_5850_1_230 → @LE.le Real Real.instLE ec83087_5850_1_128 (ec83087_5850_1_42 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_213 ec83087_5850_1_230) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_392 p ec83087_5850_1_128 (ec83087_5850_1_42 p) ec83087_5850_1_213 ec83087_5850_1_230 (ec83087_5850_1_477 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_482 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (ec83087_5850_1_16 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5850_1_155 ec83087_5850_1_115) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_390 p ec83087_5850_1_115 (ec83087_5850_1_16 p) (ec83087_5850_1_354 p) (ec83087_5850_1_478 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_483 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p) ec83087_5850_1_115 (ec83087_5850_1_354 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_387 p ec83087_5850_1_115 (ec83087_5850_1_16 p) (ec83087_5850_1_354 p) (ec83087_5850_1_478 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_484 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5850_1_16 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5850_1_155 ec83087_5850_1_115) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_388 p ec83087_5850_1_115 (ec83087_5850_1_16 p) (ec83087_5850_1_354 p) (ec83087_5850_1_478 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_485 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.mul (Nat.succ (nat_lit 335544319)) ec83087_5850_1_313) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_400 p ec83087_5850_1_313 Bool.false (nat_lit 335544319) (ec83087_5850_1_480 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_486 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 80) (ec83087_5850_1_16 p))) (Nat.mul (nat_lit 80) ec83087_5850_1_211) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_395 p (ec83087_5850_1_16 p) ec83087_5850_1_211 (nat_lit 80) (ec83087_5850_1_484 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_487 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) (ec83087_5850_1_16 p)) (Nat.mul (nat_lit 70) ec83087_5850_1_210) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_394 p (ec83087_5850_1_16 p) ec83087_5850_1_210 (nat_lit 70) (ec83087_5850_1_482 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_488 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5850_1_91 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5850_1_155 ec83087_5850_1_113) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_388 p ec83087_5850_1_113 (ec83087_5850_1_91 p) (ec83087_5850_1_349 p) (ec83087_5850_1_483 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_489 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (ec83087_5850_1_91 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5850_1_155 ec83087_5850_1_113) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_390 p ec83087_5850_1_113 (ec83087_5850_1_91 p) (ec83087_5850_1_349 p) (ec83087_5850_1_483 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_490 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p) ec83087_5850_1_113 (ec83087_5850_1_349 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_387 p ec83087_5850_1_113 (ec83087_5850_1_91 p) (ec83087_5850_1_349 p) (ec83087_5850_1_483 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_491 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) ec83087_5850_1_320 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_316 ec83087_5850_1_320) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_393 p ec83087_5850_1_316 ec83087_5850_1_320 Bool.false Bool.false (ec83087_5850_1_485 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_492 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (ec83087_5850_1_86 p) ec83087_5850_1_177 → @Eq Real (ec83087_5850_1_86 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 80) (ec83087_5850_1_16 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_215 ec83087_5850_1_177) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_397 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 80) (ec83087_5850_1_16 p)) (ec83087_5850_1_86 p) ec83087_5850_1_215 ec83087_5850_1_177 (ec83087_5850_1_486 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_493 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) ec83087_5850_1_50 ec83087_5850_1_163 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5850_1_91 p) ec83087_5850_1_50) (Nat.add ec83087_5850_1_209 ec83087_5850_1_163) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_399 p (ec83087_5850_1_91 p) ec83087_5850_1_50 ec83087_5850_1_209 ec83087_5850_1_163 (ec83087_5850_1_489 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_494 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (ec83087_5850_1_109 p) ec83087_5850_1_205 → @Eq Real (ec83087_5850_1_109 p) (ec83087_5850_1_91 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_208 ec83087_5850_1_205) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_397 p (ec83087_5850_1_91 p) (ec83087_5850_1_109 p) ec83087_5850_1_208 ec83087_5850_1_205 (ec83087_5850_1_488 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_495 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5850_1_109 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5850_1_155 ec83087_5850_1_111) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_388 p ec83087_5850_1_111 (ec83087_5850_1_109 p) (ec83087_5850_1_344 p) (ec83087_5850_1_490 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_496 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (ec83087_5850_1_109 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5850_1_155 ec83087_5850_1_111) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_390 p ec83087_5850_1_111 (ec83087_5850_1_109 p) (ec83087_5850_1_344 p) (ec83087_5850_1_490 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_497 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p) ec83087_5850_1_111 (ec83087_5850_1_344 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_387 p ec83087_5850_1_111 (ec83087_5850_1_109 p) (ec83087_5850_1_344 p) (ec83087_5850_1_490 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_498 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (ec83087_5850_1_16 p) ec83087_5850_1_210 → @LE.le Real Real.instLE (ec83087_5850_1_109 p) (ec83087_5850_1_16 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_204 ec83087_5850_1_210) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_392 p (ec83087_5850_1_109 p) (ec83087_5850_1_16 p) ec83087_5850_1_204 ec83087_5850_1_210 (ec83087_5850_1_495 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_499 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (ec83087_5850_1_94 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5850_1_155 ec83087_5850_1_107) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_390 p ec83087_5850_1_107 (ec83087_5850_1_94 p) (ec83087_5850_1_339 p) (ec83087_5850_1_497 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_500 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p) ec83087_5850_1_107 (ec83087_5850_1_339 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_387 p ec83087_5850_1_107 (ec83087_5850_1_94 p) (ec83087_5850_1_339 p) (ec83087_5850_1_497 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_501 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5850_1_94 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5850_1_155 ec83087_5850_1_107) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_388 p ec83087_5850_1_107 (ec83087_5850_1_94 p) (ec83087_5850_1_339 p) (ec83087_5850_1_497 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_502 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) ec83087_5850_1_50 ec83087_5850_1_163 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5850_1_94 p) ec83087_5850_1_50) (Nat.add ec83087_5850_1_202 ec83087_5850_1_163) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_399 p (ec83087_5850_1_94 p) ec83087_5850_1_50 ec83087_5850_1_202 ec83087_5850_1_163 (ec83087_5850_1_499 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_503 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (ec83087_5850_1_108 p) ec83087_5850_1_198 → @Eq Real (ec83087_5850_1_108 p) (ec83087_5850_1_94 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_203 ec83087_5850_1_198) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_397 p (ec83087_5850_1_94 p) (ec83087_5850_1_108 p) ec83087_5850_1_203 ec83087_5850_1_198 (ec83087_5850_1_501 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_504 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5850_1_108 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5850_1_155 ec83087_5850_1_100) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_388 p ec83087_5850_1_100 (ec83087_5850_1_108 p) (ec83087_5850_1_333 p) (ec83087_5850_1_500 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_505 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p) ec83087_5850_1_100 (ec83087_5850_1_333 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_387 p ec83087_5850_1_100 (ec83087_5850_1_108 p) (ec83087_5850_1_333 p) (ec83087_5850_1_500 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_506 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (ec83087_5850_1_108 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5850_1_155 ec83087_5850_1_100) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_390 p ec83087_5850_1_100 (ec83087_5850_1_108 p) (ec83087_5850_1_333 p) (ec83087_5850_1_500 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_507 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (ec83087_5850_1_45 p) ec83087_5850_1_239 → @LE.le Real Real.instLE (ec83087_5850_1_108 p) (ec83087_5850_1_45 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_197 ec83087_5850_1_239) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_392 p (ec83087_5850_1_108 p) (ec83087_5850_1_45 p) ec83087_5850_1_197 ec83087_5850_1_239 (ec83087_5850_1_504 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_508 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p) ec83087_5850_1_87 (ec83087_5850_1_325 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_387 p ec83087_5850_1_87 (ec83087_5850_1_32 p) (ec83087_5850_1_325 p) (ec83087_5850_1_505 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_509 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5850_1_32 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5850_1_155 ec83087_5850_1_87) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_388 p ec83087_5850_1_87 (ec83087_5850_1_32 p) (ec83087_5850_1_325 p) (ec83087_5850_1_505 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_510 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (ec83087_5850_1_32 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5850_1_155 ec83087_5850_1_87) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_390 p ec83087_5850_1_87 (ec83087_5850_1_32 p) (ec83087_5850_1_325 p) (ec83087_5850_1_505 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_511 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_5850_1_105 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec83087_5850_1_42 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_237 ec83087_5850_1_229) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_442 p (ec83087_5850_1_441 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_512 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_237 ec83087_5850_1_229) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_511 p (ec83087_5850_1_43 p ec83087_5850_1_30 ((by decide +kernel))).2.2.1

omit fit hP hm hL in
private theorem ec83087_5850_1_513 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (ec83087_5850_1_32 p)) (Nat.mul (nat_lit 7) ec83087_5850_1_196) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_394 p (ec83087_5850_1_32 p) ec83087_5850_1_196 (nat_lit 7) (ec83087_5850_1_510 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_514 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (ec83087_5850_1_42 p) ec83087_5850_1_230 → @Eq Real (ec83087_5850_1_32 p) (ec83087_5850_1_42 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_191 ec83087_5850_1_230) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_398 p (ec83087_5850_1_32 p) (ec83087_5850_1_42 p) ec83087_5850_1_191 ec83087_5850_1_230 (ec83087_5850_1_509 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_515 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5850_1_92 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5850_1_155 ec83087_5850_1_78) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_388 p ec83087_5850_1_78 (ec83087_5850_1_92 p) (ec83087_5850_1_311 p) (ec83087_5850_1_508 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_516 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (ec83087_5850_1_92 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5850_1_155 ec83087_5850_1_78) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_390 p ec83087_5850_1_78 (ec83087_5850_1_92 p) (ec83087_5850_1_311 p) (ec83087_5850_1_508 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_517 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p) ec83087_5850_1_78 (ec83087_5850_1_311 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_387 p ec83087_5850_1_78 (ec83087_5850_1_92 p) (ec83087_5850_1_311 p) (ec83087_5850_1_508 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_518 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.mul (Nat.succ (nat_lit 219902325555199999)) ec83087_5850_1_310) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_400 p ec83087_5850_1_310 Bool.false (nat_lit 219902325555199999) (ec83087_5850_1_512 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_519 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_5850_1_201 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5850_1_141 p) (ec83087_5850_1_125 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_222 ec83087_5850_1_322) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_461 p (ec83087_5850_1_426 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_520 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5850_1_92 p))) ec83087_5850_1_189 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_396 p (ec83087_5850_1_92 p) ec83087_5850_1_189 (ec83087_5850_1_516 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_521 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (ec83087_5850_1_32 p)) ec83087_5850_1_200 → @Eq Real (ec83087_5850_1_92 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (ec83087_5850_1_32 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_186 ec83087_5850_1_200) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_398 p (ec83087_5850_1_92 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (ec83087_5850_1_32 p)) ec83087_5850_1_186 ec83087_5850_1_200 (ec83087_5850_1_515 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_522 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) ec83087_5850_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5850_1_155 ec83087_5850_1_73) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_390 p ec83087_5850_1_73 ec83087_5850_1_13 (ec83087_5850_1_301 p) (ec83087_5850_1_517 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_523 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5850_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5850_1_155 ec83087_5850_1_73) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_388 p ec83087_5850_1_73 ec83087_5850_1_13 (ec83087_5850_1_301 p) (ec83087_5850_1_517 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_524 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p) ec83087_5850_1_73 (ec83087_5850_1_301 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_387 p ec83087_5850_1_73 ec83087_5850_1_13 (ec83087_5850_1_301 p) (ec83087_5850_1_517 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_525 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_5850_1_126 p) (ec83087_5850_1_103 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_242 ec83087_5850_1_217) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_422 p (ec83087_5850_1_473 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_526 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_242 ec83087_5850_1_217) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_525 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec83087_5850_1_121 p) (ec83087_5850_1_90 p) (ec83087_5850_1_207 p))

omit fit hP hm hL in
private theorem ec83087_5850_1_527 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (ec83087_5850_1_110 p) ec83087_5850_1_174 → @Eq Real (ec83087_5850_1_110 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5850_1_92 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_189 ec83087_5850_1_174) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_397 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5850_1_92 p)) (ec83087_5850_1_110 p) ec83087_5850_1_189 ec83087_5850_1_174 (ec83087_5850_1_520 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_528 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_5850_1_13) (Nat.mul (nat_lit 256) ec83087_5850_1_183) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_394 p ec83087_5850_1_13 ec83087_5850_1_183 (nat_lit 256) (ec83087_5850_1_522 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_529 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_5850_1_13)) (Nat.mul (nat_lit 10) ec83087_5850_1_182) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_395 p ec83087_5850_1_13 ec83087_5850_1_182 (nat_lit 10) (ec83087_5850_1_523 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_530 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p) ec83087_5850_1_70 (ec83087_5850_1_282 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_387 p ec83087_5850_1_70 ec83087_5850_1_17 (ec83087_5850_1_282 p) (ec83087_5850_1_524 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_531 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) ec83087_5850_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5850_1_155 ec83087_5850_1_70) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_390 p ec83087_5850_1_70 ec83087_5850_1_17 (ec83087_5850_1_282 p) (ec83087_5850_1_524 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_532 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5850_1_17) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5850_1_155 ec83087_5850_1_70) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_388 p ec83087_5850_1_70 ec83087_5850_1_17 (ec83087_5850_1_282 p) (ec83087_5850_1_524 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_533 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.mul (Nat.succ (nat_lit 511)) ec83087_5850_1_306) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_400 p ec83087_5850_1_306 Bool.false (nat_lit 511) (ec83087_5850_1_526 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_534 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) ec83087_5850_1_18 ec83087_5850_1_224 → @Eq Real ec83087_5850_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_5850_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_188 ec83087_5850_1_224) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_397 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_5850_1_13) ec83087_5850_1_18 ec83087_5850_1_188 ec83087_5850_1_224 (ec83087_5850_1_529 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_535 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_5850_1_17)) (Nat.mul (nat_lit 10) ec83087_5850_1_180) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_395 p ec83087_5850_1_17 ec83087_5850_1_180 (nat_lit 10) (ec83087_5850_1_532 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_536 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec83087_5850_1_17) (Nat.mul (nat_lit 1) ec83087_5850_1_181) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_394 p ec83087_5850_1_17 ec83087_5850_1_181 (nat_lit 1) (ec83087_5850_1_531 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_537 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (ec83087_5850_1_86 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5850_1_155 ec83087_5850_1_67) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_390 p ec83087_5850_1_67 (ec83087_5850_1_86 p) (ec83087_5850_1_261 p) (ec83087_5850_1_530 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_538 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p) ec83087_5850_1_67 (ec83087_5850_1_261 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_387 p ec83087_5850_1_67 (ec83087_5850_1_86 p) (ec83087_5850_1_261 p) (ec83087_5850_1_530 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_539 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5850_1_86 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5850_1_155 ec83087_5850_1_67) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_388 p ec83087_5850_1_67 (ec83087_5850_1_86 p) (ec83087_5850_1_261 p) (ec83087_5850_1_530 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_540 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_5850_1_84 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) (ec83087_5850_1_16 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_245 ec83087_5850_1_214) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_417 p (ec83087_5850_1_487 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_541 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_245 ec83087_5850_1_214) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_540 p (ec83087_5850_1_65 p).2.1

omit fit hP hm hL in
private theorem ec83087_5850_1_542 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) ec83087_5850_1_312 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_309 ec83087_5850_1_312) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_393 p ec83087_5850_1_309 ec83087_5850_1_312 Bool.false Bool.false (ec83087_5850_1_533 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_543 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) ec83087_5850_1_13 ec83087_5850_1_183 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5850_1_34 ec83087_5850_1_13) (Nat.add ec83087_5850_1_185 ec83087_5850_1_183) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_399 p ec83087_5850_1_34 ec83087_5850_1_13 ec83087_5850_1_185 ec83087_5850_1_183 (ec83087_5850_1_536 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_544 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5850_1_18) ec83087_5850_1_225 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5850_1_36 ec83087_5850_1_18)) (Nat.add ec83087_5850_1_184 ec83087_5850_1_225) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec83087_5850_1_391 p) ec83087_5850_1_36 ec83087_5850_1_18 ec83087_5850_1_184 ec83087_5850_1_225 (ec83087_5850_1_535 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_545 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (ec83087_5850_1_110 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5850_1_155 ec83087_5850_1_59) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_390 p ec83087_5850_1_59 (ec83087_5850_1_110 p) (ec83087_5850_1_233 p) (ec83087_5850_1_538 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_546 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5850_1_110 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5850_1_155 ec83087_5850_1_59) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_388 p ec83087_5850_1_59 (ec83087_5850_1_110 p) (ec83087_5850_1_233 p) (ec83087_5850_1_538 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_547 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p) ec83087_5850_1_59 (ec83087_5850_1_233 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_387 p ec83087_5850_1_59 (ec83087_5850_1_110 p) (ec83087_5850_1_233 p) (ec83087_5850_1_538 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_548 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.mul (Nat.succ (nat_lit 511)) ec83087_5850_1_307) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_400 p ec83087_5850_1_307 Bool.false (nat_lit 511) (ec83087_5850_1_541 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_549 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5850_1_104 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5850_1_155 ec83087_5850_1_54) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_388 p ec83087_5850_1_54 (ec83087_5850_1_104 p) (ec83087_5850_1_179 p) (ec83087_5850_1_547 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_550 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (ec83087_5850_1_104 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5850_1_155 ec83087_5850_1_54) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_390 p ec83087_5850_1_54 (ec83087_5850_1_104 p) (ec83087_5850_1_179 p) (ec83087_5850_1_547 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_551 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p) ec83087_5850_1_54 (ec83087_5850_1_179 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_387 p ec83087_5850_1_54 (ec83087_5850_1_104 p) (ec83087_5850_1_179 p) (ec83087_5850_1_547 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_552 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (ec83087_5850_1_129 p) ec83087_5850_1_250 → @Eq Real (ec83087_5850_1_129 p) (ec83087_5850_1_110 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_175 ec83087_5850_1_250) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_397 p (ec83087_5850_1_110 p) (ec83087_5850_1_129 p) ec83087_5850_1_175 ec83087_5850_1_250 (ec83087_5850_1_546 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_553 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5850_1_201 p) (ec83087_5850_1_133 p)) (Nat.add ec83087_5850_1_223 ec83087_5850_1_226) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_460 p (ec83087_5850_1_444 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_554 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5850_1_85) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5850_1_155 ec83087_5850_1_47) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_388 p ec83087_5850_1_47 ec83087_5850_1_85 (ec83087_5850_1_143 p) (ec83087_5850_1_551 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_555 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p) ec83087_5850_1_47 (ec83087_5850_1_143 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_387 p ec83087_5850_1_47 ec83087_5850_1_85 (ec83087_5850_1_143 p) (ec83087_5850_1_551 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_556 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) ec83087_5850_1_85 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5850_1_155 ec83087_5850_1_47) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_390 p ec83087_5850_1_47 ec83087_5850_1_85 (ec83087_5850_1_143 p) (ec83087_5850_1_551 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_557 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5850_1_86 p)) ec83087_5850_1_176 → @Eq Real (ec83087_5850_1_104 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5850_1_86 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_173 ec83087_5850_1_176) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_398 p (ec83087_5850_1_104 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5850_1_86 p)) ec83087_5850_1_173 ec83087_5850_1_176 (ec83087_5850_1_549 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_558 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) ec83087_5850_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5850_1_155 ec83087_5850_1_24) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_390 p ec83087_5850_1_24 ec83087_5850_1_14 (ec83087_5850_1_132 p) (ec83087_5850_1_555 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_559 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p) ec83087_5850_1_24 (ec83087_5850_1_132 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_387 p ec83087_5850_1_24 ec83087_5850_1_14 (ec83087_5850_1_132 p) (ec83087_5850_1_555 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_560 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5850_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5850_1_155 ec83087_5850_1_24) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_388 p ec83087_5850_1_24 ec83087_5850_1_14 (ec83087_5850_1_132 p) (ec83087_5850_1_555 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_561 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_5850_1_85) (Nat.mul (nat_lit 100) ec83087_5850_1_169) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_394 p ec83087_5850_1_85 ec83087_5850_1_169 (nat_lit 100) (ec83087_5850_1_556 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_562 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_5850_1_85)) (Nat.mul (nat_lit 594) ec83087_5850_1_168) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_395 p ec83087_5850_1_85 ec83087_5850_1_168 (nat_lit 594) (ec83087_5850_1_554 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_563 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) ec83087_5850_1_17 ec83087_5850_1_181 → @Eq Real ec83087_5850_1_17 ec83087_5850_1_85 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_168 ec83087_5850_1_181) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_397 p ec83087_5850_1_85 ec83087_5850_1_17 ec83087_5850_1_168 ec83087_5850_1_181 (ec83087_5850_1_554 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_564 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE ec83087_5850_1_128 (ec83087_5850_1_42 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_213 ec83087_5850_1_230) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_481 p (ec83087_5850_1_434 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_565 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_5850_1_129 p) (ec83087_5850_1_110 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_175 ec83087_5850_1_250) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_552 p (ec83087_5850_1_390 p ec83087_5850_1_154 (ec83087_5850_1_129 p) (ec83087_5850_1_385 p) (ec83087_5850_1_389 p))

omit fit hP hm hL in
private theorem ec83087_5850_1_566 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p) ec83087_5850_1_11 ec83087_5850_1_60 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_387 p ec83087_5850_1_11 (ec83087_5850_1_102 p) ec83087_5850_1_60 (ec83087_5850_1_559 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_567 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5850_1_102 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5850_1_155 ec83087_5850_1_11) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_388 p ec83087_5850_1_11 (ec83087_5850_1_102 p) ec83087_5850_1_60 (ec83087_5850_1_559 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_568 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (ec83087_5850_1_102 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5850_1_155 ec83087_5850_1_11) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_390 p ec83087_5850_1_11 (ec83087_5850_1_102 p) ec83087_5850_1_60 (ec83087_5850_1_559 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_569 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_175 ec83087_5850_1_250) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_565 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec83087_5850_1_123 p) (ec83087_5850_1_99 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec83087_5850_1_123 p) (ec83087_5850_1_99 p) Bool.false (nat_lit 1) (nat_lit 0) (ec83087_5850_1_48 (ec83087_5850_1_99 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842)))

omit fit hP hm hL in
private theorem ec83087_5850_1_570 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_5850_1_13) ec83087_5850_1_187 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_5850_1_85) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_5850_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_170 ec83087_5850_1_187) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_392 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_5850_1_85) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_5850_1_13) ec83087_5850_1_170 ec83087_5850_1_187 (ec83087_5850_1_562 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_571 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5850_1_34 ec83087_5850_1_13) ec83087_5850_1_272 → @Eq Real ec83087_5850_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5850_1_34 ec83087_5850_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_165 ec83087_5850_1_272) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_398 p ec83087_5850_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5850_1_34 ec83087_5850_1_13) ec83087_5850_1_165 ec83087_5850_1_272 (ec83087_5850_1_560 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_572 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_213 ec83087_5850_1_230) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_564 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec83087_5850_1_124 (ec83087_5850_1_25 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 ec83087_5850_1_380)

omit fit hP hm hL in
private theorem ec83087_5850_1_573 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) ec83087_5850_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5850_1_155 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_390 p (nat_lit 1) ec83087_5850_1_37 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21141395875248239995404)) (ec83087_5850_1_566 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_574 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5850_1_37) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5850_1_155 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_388 p (nat_lit 1) ec83087_5850_1_37 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21141395875248239995404)) (ec83087_5850_1_566 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_575 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) ec83087_5850_1_14 ec83087_5850_1_166 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5850_1_102 p) ec83087_5850_1_14) (Nat.add ec83087_5850_1_162 ec83087_5850_1_166) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_399 p (ec83087_5850_1_102 p) ec83087_5850_1_14 ec83087_5850_1_162 ec83087_5850_1_166 (ec83087_5850_1_568 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_576 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec83087_5850_1_42 p)) ec83087_5850_1_236 → @Eq Real (ec83087_5850_1_102 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec83087_5850_1_42 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_161 ec83087_5850_1_236) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_398 p (ec83087_5850_1_102 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec83087_5850_1_42 p)) ec83087_5850_1_161 ec83087_5850_1_236 (ec83087_5850_1_567 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_577 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.mul (Nat.succ (nat_lit 511)) ec83087_5850_1_296) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_400 p ec83087_5850_1_296 Bool.false (nat_lit 511) (ec83087_5850_1_569 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_578 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.mul (Nat.succ (nat_lit 65970697666559994879)) ec83087_5850_1_303) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_400 p ec83087_5850_1_303 Bool.false (nat_lit 65970697666559994879) (ec83087_5850_1_572 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_579 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec83087_5850_1_37) (Nat.mul (nat_lit 1048576) ec83087_5850_1_158) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_394 p ec83087_5850_1_37 ec83087_5850_1_158 (nat_lit 1048576) (ec83087_5850_1_573 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_580 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec83087_5850_1_37)) (Nat.mul (nat_lit 69) ec83087_5850_1_159) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_395 p ec83087_5850_1_37 ec83087_5850_1_159 (nat_lit 69) (ec83087_5850_1_574 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_581 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_5850_1_108 p) (ec83087_5850_1_45 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_197 ec83087_5850_1_239) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_507 p (ec83087_5850_1_425 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_582 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_197 ec83087_5850_1_239) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_581 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_5850_1_96 p) (ec83087_5850_1_28 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1 (ec83087_5850_1_97 p).1)

omit fit hP hm hL in
private theorem ec83087_5850_1_583 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_5850_1_125 p) (ec83087_5850_1_104 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_248 ec83087_5850_1_171) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_407 p (ec83087_5850_1_550 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_584 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_248 ec83087_5850_1_171) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_583 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec83087_5850_1_122 p) (ec83087_5850_1_93 p) (ec83087_5850_1_206 p))

omit fit hP hm hL in
private theorem ec83087_5850_1_585 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5850_1_37 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add (nat_lit 0) ec83087_5850_1_158) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_401 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5850_1_37 (nat_lit 0) ec83087_5850_1_158 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_5850_1_391 p)) (ec83087_5850_1_573 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_586 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add (nat_lit 0) ec83087_5850_1_158) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_585 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

omit fit hP hm hL in
private theorem ec83087_5850_1_587 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_5850_1_85) ec83087_5850_1_172 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec83087_5850_1_37) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_5850_1_85) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_164 ec83087_5850_1_172) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_401 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec83087_5850_1_37) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_5850_1_85) ec83087_5850_1_164 ec83087_5850_1_172 (ec83087_5850_1_580 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_588 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.mul (Nat.succ (nat_lit 3355443199999)) ec83087_5850_1_298) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_400 p ec83087_5850_1_298 Bool.false (nat_lit 3355443199999) (ec83087_5850_1_582 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_589 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.mul (Nat.succ (nat_lit 1507880554248147972406)) ec83087_5850_1_160) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_400 p ec83087_5850_1_160 Bool.true (nat_lit 1507880554248147972406) (ec83087_5850_1_586 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_590 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.mul (Nat.succ (nat_lit 511)) ec83087_5850_1_292) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_400 p ec83087_5850_1_292 Bool.false (nat_lit 511) (ec83087_5850_1_584 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_591 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) ec83087_5850_1_287 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_302 ec83087_5850_1_287) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_393 p ec83087_5850_1_302 ec83087_5850_1_287 Bool.false Bool.false (ec83087_5850_1_588 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_592 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) ec83087_5850_1_300 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_293 ec83087_5850_1_300) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_393 p ec83087_5850_1_293 ec83087_5850_1_300 Bool.false Bool.false (ec83087_5850_1_590 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_593 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec83087_5850_1_126 p) (ec83087_5850_1_256 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_216 ec83087_5850_1_220) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_475 p (ec83087_5850_1_462 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_594 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_5850_1_32 p) (ec83087_5850_1_42 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_191 ec83087_5850_1_230) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_514 p (ec83087_5850_1_434 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_595 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_191 ec83087_5850_1_230) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_594 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec83087_5850_1_9 p) (ec83087_5850_1_25 p) (ec83087_5850_1_7 p).2.2.2.2.2.1)

omit fit hP hm hL in
private theorem ec83087_5850_1_596 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.mul (Nat.succ (nat_lit 3583)) ec83087_5850_1_290) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_400 p ec83087_5850_1_290 Bool.false (nat_lit 3583) (ec83087_5850_1_595 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_597 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_316 ec83087_5850_1_320) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_491 p (ec83087_5850_1_457 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_598 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec83087_5850_1_128 ec83087_5850_1_15 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_219 ec83087_5850_1_212) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_471 p (ec83087_5850_1_476 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_599 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_219 ec83087_5850_1_212) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_598 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec83087_5850_1_124 Bool.false (nat_lit 10000000000) (nat_lit 1) ec83087_5850_1_114)

omit fit hP hm hL in
private theorem ec83087_5850_1_600 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.mul (Nat.succ (nat_lit 65970697666559994879)) ec83087_5850_1_291) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_400 p ec83087_5850_1_291 Bool.false (nat_lit 65970697666559994879) (ec83087_5850_1_599 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_601 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) ec83087_5850_1_351 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_352 ec83087_5850_1_351) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_393 p ec83087_5850_1_352 ec83087_5850_1_351 Bool.false Bool.false (ec83087_5850_1_597 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_602 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) ec83087_5850_1_332 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_295 ec83087_5850_1_332) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_393 p ec83087_5850_1_295 ec83087_5850_1_332 Bool.false Bool.false (ec83087_5850_1_600 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_603 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec83087_5850_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_5850_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_188 ec83087_5850_1_224) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_534 p (ec83087_5850_1_451 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_604 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_188 ec83087_5850_1_224) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_603 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel)))

omit fit hP hm hL in
private theorem ec83087_5850_1_605 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5850_1_36 ec83087_5850_1_18)) (Nat.add ec83087_5850_1_184 ec83087_5850_1_225) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_544 p (ec83087_5850_1_450 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_606 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.mul (Nat.succ (nat_lit 65970697666559994879)) ec83087_5850_1_288) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_400 p ec83087_5850_1_288 Bool.false (nat_lit 65970697666559994879) (ec83087_5850_1_604 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_607 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_5850_1_109 p) (ec83087_5850_1_16 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_204 ec83087_5850_1_210) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_498 p (ec83087_5850_1_482 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_608 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_204 ec83087_5850_1_210) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_607 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_5850_1_98 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec83087_5850_1_12 p) (ec83087_5850_1_101 p))

omit fit hP hm hL in
private theorem ec83087_5850_1_609 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) ec83087_5850_1_15 ec83087_5850_1_218 → @Eq Real ec83087_5850_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5850_1_36 ec83087_5850_1_18) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_286 ec83087_5850_1_218) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_397 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5850_1_36 ec83087_5850_1_18) ec83087_5850_1_15 ec83087_5850_1_286 ec83087_5850_1_218 (ec83087_5850_1_605 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_610 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) ec83087_5850_1_304 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_289 ec83087_5850_1_304) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_393 p ec83087_5850_1_289 ec83087_5850_1_304 Bool.false Bool.false (ec83087_5850_1_606 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_611 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.mul (Nat.succ (nat_lit 5119)) ec83087_5850_1_284) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_400 p ec83087_5850_1_284 Bool.false (nat_lit 5119) (ec83087_5850_1_608 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_612 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_5850_1_102 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec83087_5850_1_42 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_161 ec83087_5850_1_236) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_576 p (ec83087_5850_1_438 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_613 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_161 ec83087_5850_1_236) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_612 p (ec83087_5850_1_72 p).2.1

omit fit hP hm hL in
private theorem ec83087_5850_1_614 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_5850_1_109 p) (ec83087_5850_1_91 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_208 ec83087_5850_1_205) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_494 p (ec83087_5850_1_496 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_615 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_208 ec83087_5850_1_205) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_614 p (ec83087_5850_1_95 p).2

omit fit hP hm hL in
private theorem ec83087_5850_1_616 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.mul (Nat.succ (nat_lit 511)) ec83087_5850_1_280) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_400 p ec83087_5850_1_280 Bool.false (nat_lit 511) (ec83087_5850_1_613 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_617 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.mul (Nat.succ (nat_lit 5119)) ec83087_5850_1_281) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_400 p ec83087_5850_1_281 Bool.false (nat_lit 5119) (ec83087_5850_1_615 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_618 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) ec83087_5850_1_265 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_283 ec83087_5850_1_265) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_393 p ec83087_5850_1_283 ec83087_5850_1_265 Bool.false Bool.false (ec83087_5850_1_616 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_619 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_318 ec83087_5850_1_308) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_470 p (ec83087_5850_1_548 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_620 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_5850_1_256 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5850_1_201 p) (ec83087_5850_1_133 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_221 ec83087_5850_1_305) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_466 p (ec83087_5850_1_553 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_621 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_5850_1_108 p) (ec83087_5850_1_94 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_203 ec83087_5850_1_198) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_503 p (ec83087_5850_1_506 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_622 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_203 ec83087_5850_1_198) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_621 p (ec83087_5850_1_97 p).2

omit fit hP hm hL in
private theorem ec83087_5850_1_623 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.mul (Nat.succ (nat_lit 3355443199999)) ec83087_5850_1_277) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_400 p ec83087_5850_1_277 Bool.false (nat_lit 3355443199999) (ec83087_5850_1_622 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_624 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) ec83087_5850_1_285 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_279 ec83087_5850_1_285) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_393 p ec83087_5850_1_279 ec83087_5850_1_285 Bool.false Bool.false (ec83087_5850_1_623 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_625 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_5850_1_86 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 80) (ec83087_5850_1_16 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_215 ec83087_5850_1_177) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_492 p (ec83087_5850_1_537 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_626 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_215 ec83087_5850_1_177) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_625 p (ec83087_5850_1_19 p ec83087_5850_1_29 ((by decide +kernel))).2.2.1

omit fit hP hm hL in
private theorem ec83087_5850_1_627 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.mul (Nat.succ (nat_lit 511)) ec83087_5850_1_276) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_400 p ec83087_5850_1_276 Bool.false (nat_lit 511) (ec83087_5850_1_626 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_628 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) ec83087_5850_1_264 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_278 ec83087_5850_1_264) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_393 p ec83087_5850_1_278 ec83087_5850_1_264 Bool.false Bool.false (ec83087_5850_1_627 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_629 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_5850_1_92 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (ec83087_5850_1_32 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_186 ec83087_5850_1_200) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_521 p (ec83087_5850_1_513 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_630 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_186 ec83087_5850_1_200) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_629 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec83087_5850_1_9 p) ec83087_5850_1_27 ((by decide +kernel))).2.2.1

omit fit hP hm hL in
private theorem ec83087_5850_1_631 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.mul (Nat.succ (nat_lit 511)) ec83087_5850_1_274) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_400 p ec83087_5850_1_274 Bool.false (nat_lit 511) (ec83087_5850_1_630 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_632 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_309 ec83087_5850_1_312) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_542 p (ec83087_5850_1_518 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_633 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5850_1_34 ec83087_5850_1_13) (Nat.add ec83087_5850_1_185 ec83087_5850_1_183) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_543 p (ec83087_5850_1_522 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_634 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5850_1_91 p) ec83087_5850_1_50) (Nat.add ec83087_5850_1_209 ec83087_5850_1_163) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_493 p (ec83087_5850_1_579 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_635 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_5850_1_110 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5850_1_92 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_189 ec83087_5850_1_174) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_527 p (ec83087_5850_1_545 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_636 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_189 ec83087_5850_1_174) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_635 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec83087_5850_1_81 p)).1

omit fit hP hm hL in
private theorem ec83087_5850_1_637 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.mul (Nat.succ (nat_lit 511)) ec83087_5850_1_268) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_400 p ec83087_5850_1_268 Bool.false (nat_lit 511) (ec83087_5850_1_636 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_638 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5850_1_94 p) ec83087_5850_1_50) (Nat.add ec83087_5850_1_202 ec83087_5850_1_163) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_502 p (ec83087_5850_1_579 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_639 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec83087_5850_1_17 ec83087_5850_1_85 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_168 ec83087_5850_1_181) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_563 p (ec83087_5850_1_531 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_640 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_168 ec83087_5850_1_181) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_639 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

omit fit hP hm hL in
private theorem ec83087_5850_1_641 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_5850_1_104 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5850_1_86 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_173 ec83087_5850_1_176) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_557 p (ec83087_5850_1_539 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_642 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_173 ec83087_5850_1_176) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_641 p (ec83087_5850_1_83 p).1

omit fit hP hm hL in
private theorem ec83087_5850_1_643 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_5850_1_85) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_5850_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_170 ec83087_5850_1_187) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_570 p (ec83087_5850_1_528 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_644 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_170 ec83087_5850_1_187) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_643 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

omit fit hP hm hL in
private theorem ec83087_5850_1_645 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.mul (Nat.succ (nat_lit 659706976665599948287)) ec83087_5850_1_262) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_400 p ec83087_5850_1_262 Bool.false (nat_lit 659706976665599948287) (ec83087_5850_1_640 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_646 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.mul (Nat.succ (nat_lit 511)) ec83087_5850_1_263) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_400 p ec83087_5850_1_263 Bool.false (nat_lit 511) (ec83087_5850_1_642 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_647 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.mul (Nat.succ (nat_lit 2576980377599999797)) ec83087_5850_1_267) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_400 p ec83087_5850_1_267 Bool.false (nat_lit 2576980377599999797) (ec83087_5850_1_644 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_648 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) ec83087_5850_1_275 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_269 ec83087_5850_1_275) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_393 p ec83087_5850_1_269 ec83087_5850_1_275 Bool.false Bool.false (ec83087_5850_1_647 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_649 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec83087_5850_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5850_1_36 ec83087_5850_1_18) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_286 ec83087_5850_1_218) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_609 p (ec83087_5850_1_467 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_650 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_286 ec83087_5850_1_218) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_649 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel)))

omit fit hP hm hL in
private theorem ec83087_5850_1_651 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.mul (Nat.succ (nat_lit 65970697666559994879)) ec83087_5850_1_331) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_400 p ec83087_5850_1_331 Bool.false (nat_lit 65970697666559994879) (ec83087_5850_1_650 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_652 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5850_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5850_1_102 p) ec83087_5850_1_14) (Nat.add ec83087_5850_1_162 ec83087_5850_1_166) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_575 p (ec83087_5850_1_558 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_653 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec83087_5850_1_37) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_5850_1_85) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_164 ec83087_5850_1_172) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_587 p (ec83087_5850_1_561 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_654 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_164 ec83087_5850_1_172) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_653 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1

omit fit hP hm hL in
private theorem ec83087_5850_1_655 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.mul (Nat.succ (nat_lit 21904333209599998282)) ec83087_5850_1_258) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_400 p ec83087_5850_1_258 Bool.true (nat_lit 21904333209599998282) (ec83087_5850_1_654 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_656 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) ec83087_5850_1_294 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_259 ec83087_5850_1_294) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_393 p ec83087_5850_1_259 ec83087_5850_1_294 Bool.true Bool.false (ec83087_5850_1_655 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_657 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_5850_1_106 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5850_1_91 p) ec83087_5850_1_50) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_240 ec83087_5850_1_270) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_436 p (ec83087_5850_1_634 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_658 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_240 ec83087_5850_1_270) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_657 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec83087_5850_1_91 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec83087_5850_1_28 p) ec83087_5850_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 5000))).1)

omit fit hP hm hL in
private theorem ec83087_5850_1_659 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.mul (Nat.succ (nat_lit 5119)) ec83087_5850_1_329) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_400 p ec83087_5850_1_329 Bool.true (nat_lit 5119) (ec83087_5850_1_658 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_660 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_293 ec83087_5850_1_300) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_592 p (ec83087_5850_1_577 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_661 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) ec83087_5850_1_338 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_348 ec83087_5850_1_338) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_393 p ec83087_5850_1_348 ec83087_5850_1_338 Bool.false Bool.false (ec83087_5850_1_660 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_662 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_5850_1_141 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5850_1_102 p) ec83087_5850_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_247 ec83087_5850_1_257) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_412 p (ec83087_5850_1_652 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_663 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_247 ec83087_5850_1_257) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_662 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec83087_5850_1_139 p) (ec83087_5850_1_89 p) Bool.false (nat_lit 10) (nat_lit 1) (ec83087_5850_1_137 p) ((by decide +kernel))).1 ((ec83087_5850_1_72 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5850_1_124 (ec83087_5850_1_25 p) ec83087_5850_1_380 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1)))

omit fit hP hm hL in
private theorem ec83087_5850_1_664 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.mul (Nat.succ (nat_lit 511)) ec83087_5850_1_323) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_400 p ec83087_5850_1_323 Bool.false (nat_lit 511) (ec83087_5850_1_663 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_665 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_5850_1_105 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5850_1_94 p) ec83087_5850_1_50) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_231 ec83087_5850_1_266) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_447 p (ec83087_5850_1_638 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_666 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_231 ec83087_5850_1_266) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_665 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec83087_5850_1_94 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec83087_5850_1_25 p) ec83087_5850_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 150))).1)

omit fit hP hm hL in
private theorem ec83087_5850_1_667 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) ec83087_5850_1_359 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_324 ec83087_5850_1_359) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_393 p ec83087_5850_1_324 ec83087_5850_1_359 Bool.false Bool.false (ec83087_5850_1_664 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_668 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.mul (Nat.succ (nat_lit 3355443199999)) ec83087_5850_1_326) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_400 p ec83087_5850_1_326 Bool.true (nat_lit 3355443199999) (ec83087_5850_1_666 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_669 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) ec83087_5850_1_330 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_327 ec83087_5850_1_330) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_393 p ec83087_5850_1_327 ec83087_5850_1_330 Bool.true Bool.true (ec83087_5850_1_668 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_670 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_289 ec83087_5850_1_304) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_610 p (ec83087_5850_1_578 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_671 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) ec83087_5850_1_345 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_347 ec83087_5850_1_345) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_393 p ec83087_5850_1_347 ec83087_5850_1_345 Bool.false Bool.false (ec83087_5850_1_670 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_672 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_302 ec83087_5850_1_287) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_591 p (ec83087_5850_1_611 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_673 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_352 ec83087_5850_1_351) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_601 p (ec83087_5850_1_619 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_674 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec83087_5850_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5850_1_34 ec83087_5850_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_165 ec83087_5850_1_272) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_571 p (ec83087_5850_1_633 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_675 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_165 ec83087_5850_1_272) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_674 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) ((by decide +kernel)) ((by decide +kernel)))

omit fit hP hm hL in
private theorem ec83087_5850_1_676 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) ec83087_5850_1_363 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_368 ec83087_5850_1_363) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_393 p ec83087_5850_1_368 ec83087_5850_1_363 Bool.false Bool.false (ec83087_5850_1_673 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_677 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.mul (Nat.succ (nat_lit 511)) ec83087_5850_1_314) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_400 p ec83087_5850_1_314 Bool.false (nat_lit 511) (ec83087_5850_1_675 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_678 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) ec83087_5850_1_271 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_317 ec83087_5850_1_271) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_393 p ec83087_5850_1_317 ec83087_5850_1_271 Bool.false Bool.false (ec83087_5850_1_677 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_679 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_279 ec83087_5850_1_285) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_624 p (ec83087_5850_1_617 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_680 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) ec83087_5850_1_350 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_343 ec83087_5850_1_350) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_393 p ec83087_5850_1_343 ec83087_5850_1_350 Bool.false Bool.false (ec83087_5850_1_679 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_681 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_295 ec83087_5850_1_332) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_602 p (ec83087_5850_1_651 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_682 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_259 ec83087_5850_1_294) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_656 p (ec83087_5850_1_596 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_683 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_283 ec83087_5850_1_265) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_618 p (ec83087_5850_1_646 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_684 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_278 ec83087_5850_1_264) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_628 p (ec83087_5850_1_645 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_685 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_269 ec83087_5850_1_275) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_648 p (ec83087_5850_1_631 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_686 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) ec83087_5850_1_353 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_337 ec83087_5850_1_353) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_393 p ec83087_5850_1_337 ec83087_5850_1_353 Bool.false Bool.false (ec83087_5850_1_685 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_687 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_327 ec83087_5850_1_330) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_669 p (ec83087_5850_1_659 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_688 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) ec83087_5850_1_369 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_356 ec83087_5850_1_369) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_393 p ec83087_5850_1_356 ec83087_5850_1_369 Bool.true Bool.false (ec83087_5850_1_687 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_689 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_317 ec83087_5850_1_271) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_678 p (ec83087_5850_1_637 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_690 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) ec83087_5850_1_336 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_346 ec83087_5850_1_336) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_393 p ec83087_5850_1_346 ec83087_5850_1_336 Bool.false Bool.false (ec83087_5850_1_689 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_691 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_343 ec83087_5850_1_350) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_680 p (ec83087_5850_1_632 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_692 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_347 ec83087_5850_1_345) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_671 p (ec83087_5850_1_672 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_693 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) ec83087_5850_1_378 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_364 ec83087_5850_1_378) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_393 p ec83087_5850_1_364 ec83087_5850_1_378 Bool.false Bool.true (ec83087_5850_1_692 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_694 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_348 ec83087_5850_1_338) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_661 p (ec83087_5850_1_683 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_695 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_337 ec83087_5850_1_353) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_686 p (ec83087_5850_1_681 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_696 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_346 ec83087_5850_1_336) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_690 p (ec83087_5850_1_684 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_697 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) ec83087_5850_1_366 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_362 ec83087_5850_1_366) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_393 p ec83087_5850_1_362 ec83087_5850_1_366 Bool.false Bool.false (ec83087_5850_1_696 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_698 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_368 ec83087_5850_1_363) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_676 p (ec83087_5850_1_694 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_699 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_362 ec83087_5850_1_366) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_697 p (ec83087_5850_1_695 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_700 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) ec83087_5850_1_402 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5850_1_391 p) (Nat.add ec83087_5850_1_381 ec83087_5850_1_402) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_393 p ec83087_5850_1_381 ec83087_5850_1_402 Bool.false Bool.true (ec83087_5850_1_699 p)

omit fit hP hm hL in
private theorem ec83087_5850_1_701 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec83087_5850_1_254 p) (ec83087_5850_1_117 p)) → @LT.lt Real Real.instLT (ec83087_5850_1_117 p) (ec83087_5850_1_254 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec83087_5850_1_254 p) (ec83087_5850_1_117 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec83087_5850_1_254 p) (ec83087_5850_1_117 p) h

omit fit hP hm hL in
private theorem ec83087_5850_1_702 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec83087_5850_1_254 p) (ec83087_5850_1_117 p)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5850_1_255 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec83087_5850_1_254 p) (ec83087_5850_1_117 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5850_1_121 p) (ec83087_5850_1_255 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5850_1_90 p) (ec83087_5850_1_121 p) ((ec83087_5850_1_88 p).2.2.1 (ec83087_5850_1_8 p ec83087_5850_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 35))).1) (ec83087_5850_1_260 p)) (ec83087_5850_1_701 p h)

omit fit hP hm hL in
private theorem ec83087_5850_1_703 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec83087_5850_1_254 p) (ec83087_5850_1_117 p)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec83087_5850_1_254 p) (ec83087_5850_1_117 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p) (Nat.add ec83087_5850_1_403 ec83087_5850_1_404) (ec83087_5850_1_393 p ec83087_5850_1_403 ec83087_5850_1_404 Bool.true Bool.true (ec83087_5850_1_393 p ec83087_5850_1_377 ec83087_5850_1_384 Bool.true Bool.false (ec83087_5850_1_393 p ec83087_5850_1_358 ec83087_5850_1_365 Bool.true Bool.false (ec83087_5850_1_393 p ec83087_5850_1_328 ec83087_5850_1_340 Bool.true Bool.true (ec83087_5850_1_393 p ec83087_5850_1_299 ec83087_5850_1_167 Bool.true Bool.true (ec83087_5850_1_400 p ec83087_5850_1_297 Bool.true (nat_lit 511) (ec83087_5850_1_593 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec83087_5850_1_121 p) (ec83087_5850_1_255 p) (ec83087_5850_1_701 p h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5850_1_90 p) (ec83087_5850_1_121 p) ((ec83087_5850_1_88 p).1 ((ec83087_5850_1_65 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5850_1_98 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec83087_5850_1_101 p) (ec83087_5850_1_12 p)))) (ec83087_5850_1_260 p))))) (ec83087_5850_1_589 p)) (ec83087_5850_1_682 p)) (ec83087_5850_1_691 p)) (ec83087_5850_1_698 p)) (ec83087_5850_1_700 p (ec83087_5850_1_693 p (ec83087_5850_1_688 p (ec83087_5850_1_667 p (ec83087_5850_1_393 p ec83087_5850_1_335 ec83087_5850_1_342 Bool.false Bool.false (ec83087_5850_1_400 p ec83087_5850_1_334 Bool.false (nat_lit 511) (ec83087_5850_1_620 p ((ec83087_5850_1_253 p).2.2.2.2.1 (ec83087_5850_1_702 p h)))) (ec83087_5850_1_400 p ec83087_5850_1_341 Bool.false (nat_lit 511) (ec83087_5850_1_519 p ((ec83087_5850_1_190 p).2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec83087_5850_1_199 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec83087_5850_1_199 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec83087_5850_1_255 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec83087_5850_1_199 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5850_1_130 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec83087_5850_1_255 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec83087_5850_1_253 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5850_1_130 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec83087_5850_1_130 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec83087_5850_1_130 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec83087_5850_1_255 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec83087_5850_1_252 p).1 ((ec83087_5850_1_190 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 44) ec83087_5850_1_20 (ec83087_5850_1_178 p) (Nat.add ec83087_5850_1_63 ec83087_5850_1_77) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5850_1_139 p) (nat_lit 0) (ec83087_5850_1_38 ec83087_5850_1_0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec83087_5850_1_192 p)) (ec83087_5850_1_193 p ec83087_5850_1_0 (ec83087_5850_1_139 p) (ec83087_5850_1_112 p) (ec83087_5850_1_194 p)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5850_1_192 p) ec83087_5850_1_63 ec83087_5850_1_77 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5850_1_192 p) ec83087_5850_1_55 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_5850_1_192 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5850_1_89 p) (nat_lit 0) ec83087_5850_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_5850_1_192 p)) (ec83087_5850_1_195 p (nat_lit 1) (ec83087_5850_1_89 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec83087_5850_1_321 p)) ((ec83087_5850_1_71 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (OAI.NumberTheory.ABC.Effective.Params.s p)).1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_5850_1_192 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec83087_5850_1_89 p)) (ec83087_5850_1_139 p) ec83087_5850_1_56 ec83087_5850_1_53 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5850_1_192 p) (ec83087_5850_1_89 p) ec83087_5850_1_49 (nat_lit 10) (ec83087_5850_1_193 p (nat_lit 1) (ec83087_5850_1_89 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec83087_5850_1_321 p))) (ec83087_5850_1_195 p ec83087_5850_1_0 (ec83087_5850_1_139 p) (ec83087_5850_1_112 p) (ec83087_5850_1_194 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec83087_5850_1_139 p) (ec83087_5850_1_89 p) Bool.false (nat_lit 10) (nat_lit 0) (ec83087_5850_1_137 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5850_1_93 p) (ec83087_5850_1_122 p) ((ec83087_5850_1_83 p).2.2.2.1 (ec83087_5850_1_8 p ec83087_5850_1_29 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 40))).1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec83087_5850_1_122 p) (ec83087_5850_1_93 p) (ec83087_5850_1_206 p))))) (ec83087_5850_1_702 p h))))) (ec83087_5850_1_702 p h)))))))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Repair by one letter. -/
private lemma letter_q842_oai (ℓ : p.primes) :
    ∀ a ∈ alphabet p.s ℓ W,
      Match (fun b : Idx => b.1.val) (fun b => b.1.val * a) ε ∧
      IdTrip P ℓ (fun b : Idx => b.1.val) (fun b => b.1.val * a)
        (p.q * p.X ^ 150) (ε + 2 * ε) := by
  rintro _ ⟨i, t, ht, hd, rfl⟩
  have hW : 0 ≤ W := pow_nonneg p.X_pos_q842.le _
  refine ⟨match_batch (fun _ => stable_q842 hL (Tiny.simple_q842 i hW ht)), ?_⟩
  -- Insert the Hermite node offsets j and rematch simultaneously
  -- after the move, undoing this permutation.
  have offsets : Match (fun b : Idx => b.1.val)
      (fun b => b.1.val * simple i (b.2.1.val : ℤ)) ε := by
    refine match_batch fun j => ?_
    change Match Box.val (fun g : Box p.s L => g.val * simple i (j.1.val : ℤ)) ε
    refine stable_q842 hL (Tiny.simple_q842 i hW ?_)
    exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec83087_5475_1_66 m ν j) (ec83087_5475_1_76 p)) (ec83087_5475_1_702 p m ν hm j))
  refine IdTrip.rematch_q842 (· * simple i t) offsets (IdTrip.batch_q842 fun g => ?_)
  simp only [Function.comp_apply, mul_assoc, ← simple_add_q842, add_comm _ t]
  refine (hermite_idTrip_q842 fit P hP i g.val t ℓ (p.prime_q842 ℓ) ?_ hd).mono_q842 ?_ ?_
  · exact (@Classical.byContradiction (@LE.le Nat instLENat m (ec83087_5746_1_64 p ℓ)) (ec83087_5746_1_663_q842 p m hm ℓ))
  · exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec83087_5791_1_3738 p m ν ℓ t) (ec83087_5791_1_1534 p)) (ec83087_5791_1_9284_q842 p m ν hm fit ℓ t ht))
  · exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec83087_5850_1_254 p) (ec83087_5850_1_117 p)) (ec83087_5850_1_703 p))

end

end OAI.NumberTheory.ABC.Effective.Fold
end
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Fold.letter_q842_oai := @OAI.NumberTheory.ABC.Effective.Fold.letter_q842_oai
