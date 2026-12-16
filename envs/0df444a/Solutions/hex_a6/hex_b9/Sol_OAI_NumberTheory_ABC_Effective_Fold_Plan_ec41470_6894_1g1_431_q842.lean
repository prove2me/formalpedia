-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_6894_1g1_431_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:44:50.83721+00:00
-- url     : https://prove2.me/submissions/ec20566a-d8ae-42c3-8ec3-2769cc34d40c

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
import Definitions.hex_cd.hex_73.Def_OAIQ842AE016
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
import Theorems.hex_b1.hex_5b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLe_q842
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
import Theorems.hex_b3.hex_95.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq_q842
import Theorems.hex_2c.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_q842
import Theorems.hex_1e.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_q842
import Theorems.hex_a9.hex_e8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules_q842
import Theorems.hex_b0.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_q842
import Theorems.hex_b7.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_q842
import Theorems.hex_0c.hex_62.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_q842
import Theorems.hex_54.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_q842
import Theorems.hex_7d.hex_b7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_q842
import Theorems.hex_77.hex_17.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS_q842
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

private theorem ec41470_2000_1_352 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_95 (ec41470_2000_1_266 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_95 (ec41470_2000_1_18 p) (ec41470_2000_1_266 p) (ec41470_2000_1_344 p r)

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

private theorem ec41470_2000_1_417 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec41470_2000_1_77)) (Nat.mul (nat_lit 594) ec41470_2000_1_136) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_304 p r ec41470_2000_1_77 ec41470_2000_1_136 (nat_lit 594) (ec41470_2000_1_409 p r)

private theorem ec41470_2000_1_423 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_2000_1_13) ec41470_2000_1_163 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec41470_2000_1_77) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_2000_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_140 ec41470_2000_1_163) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_301 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec41470_2000_1_77) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_2000_1_13) ec41470_2000_1_140 ec41470_2000_1_163 (ec41470_2000_1_417 p r)

private theorem ec41470_2000_1_458 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_2000_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_2000_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_165 ec41470_2000_1_153) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_372 p r (ec41470_2000_1_380 p r)

private theorem ec41470_2000_1_459 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_165 ec41470_2000_1_153) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_458 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel)))

private theorem ec41470_2000_1_465 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_2000_1_33 ec41470_2000_1_16)) (Nat.add ec41470_2000_1_156 ec41470_2000_1_152) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_383 p r (ec41470_2000_1_381 p r)

private theorem ec41470_2000_1_467 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) ec41470_2000_1_12 ec41470_2000_1_147 → @Eq Real ec41470_2000_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_2000_1_33 ec41470_2000_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_212 ec41470_2000_1_147) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_302 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_2000_1_33 ec41470_2000_1_16) ec41470_2000_1_12 ec41470_2000_1_212 ec41470_2000_1_147 (ec41470_2000_1_465 p r)

private theorem ec41470_2000_1_471 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec41470_2000_1_77) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_2000_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_140 ec41470_2000_1_163) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_423 p r (ec41470_2000_1_368 p r)

private theorem ec41470_2000_1_472 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_140 ec41470_2000_1_163) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_471 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec41470_2000_1_503 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_2000_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_2000_1_33 ec41470_2000_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_212 ec41470_2000_1_147) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_467 p r (ec41470_2000_1_400 p r)

private theorem ec41470_2000_1_504 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_212 ec41470_2000_1_147) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_503 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec41470_2444_1_21 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_2444_1_15 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_2444_1_15 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_2444_1_15 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_2444_1_15 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_2444_1_15 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_2444_1_15 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_2444_1_15 p) → @LE.le Real Real.instLE (ec41470_2444_1_15 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_2444_1_15 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec41470_2444_1_15 p)

private theorem ec41470_2444_1_36 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_2444_1_15 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_2444_1_15 p) ec41470_2444_1_11)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_2444_1_15 p) ec41470_2444_1_11)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_2444_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_2444_1_15 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_2444_1_15 p) → @LE.le Real Real.instLE (ec41470_2444_1_15 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_2444_1_15 p) ec41470_2444_1_11) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_2444_1_21 p ec41470_2444_1_11 ((by decide +kernel))).2

private theorem ec41470_2444_1_59 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec41470_2444_1_43 ec41470_2444_1_10) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec41470_2444_1_10) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec41470_2444_1_10) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec41470_2444_1_43 ec41470_2444_1_10 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec41470_2444_1_95 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_2444_1_9 ec41470_2444_1_93 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_2444_1_9 ec41470_2444_1_93) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_2444_1_9 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec41470_2444_1_9 ec41470_2444_1_93

private theorem ec41470_2444_1_96 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_2444_1_9 ec41470_2444_1_93 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_2444_1_9 ec41470_2444_1_93) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_2444_1_9 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec41470_2444_1_9 ec41470_2444_1_93

private theorem ec41470_2444_1_97 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_2444_1_9 ec41470_2444_1_93 ec41470_2444_1_9 ec41470_2444_1_93 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec41470_2444_1_9 ec41470_2444_1_93

private theorem ec41470_2444_1_132 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_2444_1_9 ec41470_2444_1_93 ec41470_2444_1_0 ec41470_2444_1_31 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec41470_2444_1_9 ec41470_2444_1_93 ec41470_2444_1_0 ec41470_2444_1_70 ec41470_2444_1_31 ec41470_2444_1_97

private theorem ec41470_2444_1_145 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8921468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8921468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8921468) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r)

private theorem ec41470_2444_1_146 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8921468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8921468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8921468) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_2444_1_51 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r)

private theorem ec41470_2444_1_147 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8921468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8921468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8921468) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_2444_1_51 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r)

private theorem ec41470_2444_1_149 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) ec41470_2444_1_51 (ec41470_2444_1_144 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r)

private theorem ec41470_2444_1_157 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2444_1_148 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2444_1_148 p r) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2444_1_148 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec41470_2444_1_148 p r)

private theorem ec41470_2444_1_160 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) ec41470_2444_1_48 (ec41470_2444_1_142 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_145 p r ec41470_2444_1_48 (ec41470_2444_1_92 p) (ec41470_2444_1_142 p r) (ec41470_2444_1_149 p r)

private theorem ec41470_2444_1_161 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_2444_1_70 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec41470_2444_1_9 ec41470_2444_1_93 (Nat.add ec41470_2444_1_32 ec41470_2444_1_42) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_2444_1_70 (nat_lit 0) (ec41470_2444_1_16 ec41470_2444_1_0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec41470_2444_1_98) (ec41470_2444_1_96 ec41470_2444_1_0 ec41470_2444_1_70 ec41470_2444_1_31 ec41470_2444_1_97) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_2444_1_98 ec41470_2444_1_32 ec41470_2444_1_42 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_2444_1_98 ec41470_2444_1_26 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_2444_1_98 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_2444_1_18 (nat_lit 0) ec41470_2444_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec41470_2444_1_98) (ec41470_2444_1_95 (nat_lit 1) ec41470_2444_1_18 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_2444_1_132) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_2444_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec41470_2444_1_18) ec41470_2444_1_70 ec41470_2444_1_27 ec41470_2444_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_2444_1_98 ec41470_2444_1_18 ec41470_2444_1_23 (nat_lit 10000000000) (ec41470_2444_1_96 (nat_lit 1) ec41470_2444_1_18 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_2444_1_132)) (ec41470_2444_1_95 ec41470_2444_1_0 ec41470_2444_1_70 ec41470_2444_1_31 ec41470_2444_1_97) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec41470_2444_1_70 ec41470_2444_1_18 Bool.false (nat_lit 10000000000) (nat_lit 0) ec41470_2444_1_59)))

private theorem ec41470_2444_1_162 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_2444_1_15 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_2444_1_70 (ec41470_2444_1_15 p) ec41470_2444_1_161 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1

private theorem ec41470_2444_1_163 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) ec41470_2444_1_44 (ec41470_2444_1_140 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_145 p r ec41470_2444_1_44 (ec41470_2444_1_13 p r) (ec41470_2444_1_140 p) (ec41470_2444_1_160 p r)

private theorem ec41470_2444_1_164 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) ec41470_2444_1_40 (ec41470_2444_1_137 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_145 p r ec41470_2444_1_40 (ec41470_2444_1_50 p) (ec41470_2444_1_137 p) (ec41470_2444_1_163 p r)

private theorem ec41470_2444_1_165 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) ec41470_2444_1_38 (ec41470_2444_1_134 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_145 p r ec41470_2444_1_38 ec41470_2444_1_8 (ec41470_2444_1_134 p) (ec41470_2444_1_164 p r)

private theorem ec41470_2444_1_166 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r)) ec41470_2444_1_6 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_2444_1_51 ec41470_2444_1_35) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_147 p r ec41470_2444_1_35 ec41470_2444_1_6 (ec41470_2444_1_133 p) (ec41470_2444_1_165 p r)

private theorem ec41470_2444_1_167 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) ec41470_2444_1_35 (ec41470_2444_1_133 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_145 p r ec41470_2444_1_35 ec41470_2444_1_6 (ec41470_2444_1_133 p) (ec41470_2444_1_165 p r)

private theorem ec41470_2444_1_168 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) ec41470_2444_1_34 (ec41470_2444_1_129 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_145 p r ec41470_2444_1_34 ec41470_2444_1_5 (ec41470_2444_1_129 p) (ec41470_2444_1_167 p r)

private theorem ec41470_2444_1_169 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) ec41470_2444_1_30 (ec41470_2444_1_128 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_145 p r ec41470_2444_1_30 ec41470_2444_1_7 (ec41470_2444_1_128 p) (ec41470_2444_1_168 p r)

private theorem ec41470_2444_1_170 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) ec41470_2444_1_28 (ec41470_2444_1_122 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_145 p r ec41470_2444_1_28 ec41470_2444_1_45 (ec41470_2444_1_122 p) (ec41470_2444_1_169 p r)

private theorem ec41470_2444_1_172 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) ec41470_2444_1_20 (ec41470_2444_1_114 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_145 p r ec41470_2444_1_20 (ec41470_2444_1_24 p) (ec41470_2444_1_114 p) (ec41470_2444_1_170 p r)

private theorem ec41470_2444_1_178 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2444_1_148 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_2444_1_49 p) ec41470_2444_1_6) (Nat.add ec41470_2444_1_62 ec41470_2444_1_79) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec41470_2444_1_148 p r) (ec41470_2444_1_49 p) ec41470_2444_1_6 ec41470_2444_1_62 ec41470_2444_1_79 (ec41470_2444_1_147 p r ec41470_2444_1_12 (ec41470_2444_1_49 p) ec41470_2444_1_94 (ec41470_2444_1_172 p r)) (ec41470_2444_1_166 p r)

private theorem ec41470_2444_1_182 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_2444_1_92 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_2444_1_49 p) ec41470_2444_1_6) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2444_1_148 p r) (Nat.add ec41470_2444_1_90 ec41470_2444_1_107) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_157 p r (ec41470_2444_1_92 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_2444_1_49 p) ec41470_2444_1_6) ec41470_2444_1_90 ec41470_2444_1_107 (ec41470_2444_1_146 p r ec41470_2444_1_48 (ec41470_2444_1_92 p) (ec41470_2444_1_142 p r) (ec41470_2444_1_149 p r)) (ec41470_2444_1_178 p r)

private theorem ec41470_2444_1_191 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2444_1_148 p r) (Nat.add ec41470_2444_1_90 ec41470_2444_1_107) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_182 p r ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_2444_1_89 p) (ec41470_2444_1_46 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec41470_2444_1_41 (ec41470_2444_1_46 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 2))) ((by decide +kernel))).1 ((ec41470_2444_1_36 p).1 (ec41470_2444_1_162 p)))

private theorem ec41470_6787_1g1_28 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_6787_1g1_16 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_6787_1g1_16 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_6787_1g1_16 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_6787_1g1_16 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_6787_1g1_16 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_6787_1g1_16 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_6787_1g1_16 p) → @LE.le Real Real.instLE (ec41470_6787_1g1_16 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_6787_1g1_16 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec41470_6787_1g1_16 p)

private theorem ec41470_6787_1g1_44 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_6787_1g1_16 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_6787_1g1_16 p) ec41470_6787_1g1_19)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_6787_1g1_16 p) ec41470_6787_1g1_19)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_6787_1g1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_6787_1g1_16 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_6787_1g1_16 p) → @LE.le Real Real.instLE (ec41470_6787_1g1_16 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_6787_1g1_16 p) ec41470_6787_1g1_19) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_6787_1g1_28 p ec41470_6787_1g1_19 ((by decide +kernel))).2

private theorem ec41470_6787_1g1_65 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec41470_6787_1g1_48 ec41470_6787_1g1_12) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec41470_6787_1g1_12) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec41470_6787_1g1_12) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec41470_6787_1g1_48 ec41470_6787_1g1_12 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec41470_6787_1g1_105 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_6787_1g1_11 ec41470_6787_1g1_97 ec41470_6787_1g1_11 ec41470_6787_1g1_97 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec41470_6787_1g1_11 ec41470_6787_1g1_97

private theorem ec41470_6787_1g1_106 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_6787_1g1_11 ec41470_6787_1g1_97 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_6787_1g1_11 ec41470_6787_1g1_97) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_6787_1g1_11 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec41470_6787_1g1_11 ec41470_6787_1g1_97

private theorem ec41470_6787_1g1_107 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_6787_1g1_11 ec41470_6787_1g1_97 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_6787_1g1_11 ec41470_6787_1g1_97) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_6787_1g1_11 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec41470_6787_1g1_11 ec41470_6787_1g1_97

private theorem ec41470_6787_1g1_171 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_6787_1g1_11 ec41470_6787_1g1_97 ec41470_6787_1g1_0 ec41470_6787_1g1_35 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec41470_6787_1g1_11 ec41470_6787_1g1_97 ec41470_6787_1g1_0 ec41470_6787_1g1_69 ec41470_6787_1g1_35 ec41470_6787_1g1_105

private theorem ec41470_6787_1g1_205 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12070996) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12070996) ec41470_6787_1g1_70 (ec41470_6787_1g1_204 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12070996) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12070996) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12070996) ec41470_6787_1g1_70 (ec41470_6787_1g1_204 p r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_6787_1g1_70 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 12070996) ec41470_6787_1g1_70 (ec41470_6787_1g1_204 p r)

private theorem ec41470_6787_1g1_206 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12070996) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12070996) ec41470_6787_1g1_70 (ec41470_6787_1g1_204 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12070996) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12070996) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12070996) ec41470_6787_1g1_70 (ec41470_6787_1g1_204 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_6787_1g1_70 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 12070996) ec41470_6787_1g1_70 (ec41470_6787_1g1_204 p r)

private theorem ec41470_6787_1g1_208 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12070996) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12070996) ec41470_6787_1g1_70 (ec41470_6787_1g1_204 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12070996) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12070996) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12070996) ec41470_6787_1g1_70 (ec41470_6787_1g1_204 p r) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 12070996) ec41470_6787_1g1_70 (ec41470_6787_1g1_204 p r)

private theorem ec41470_6787_1g1_209 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12070996) ec41470_6787_1g1_70 (ec41470_6787_1g1_204 p r) ec41470_6787_1g1_70 (ec41470_6787_1g1_204 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 12070996) ec41470_6787_1g1_70 (ec41470_6787_1g1_204 p r)

private theorem ec41470_6787_1g1_210 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6787_1g1_207 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6787_1g1_207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_6787_1g1_207 p r)

private theorem ec41470_6787_1g1_216 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6787_1g1_207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6787_1g1_207 p r) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6787_1g1_207 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec41470_6787_1g1_207 p r)

private theorem ec41470_6787_1g1_217 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6787_1g1_207 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6787_1g1_207 p r) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6787_1g1_207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec41470_6787_1g1_207 p r)

private theorem ec41470_6787_1g1_220 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6787_1g1_207 p r) ec41470_6787_1g1_5 ec41470_6787_1g1_110 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6787_1g1_207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_6787_1g1_5) (Nat.mul n ec41470_6787_1g1_110) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6787_1g1_210 p r ec41470_6787_1g1_5 ec41470_6787_1g1_110

private theorem ec41470_6787_1g1_224 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_6787_1g1_69 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec41470_6787_1g1_11 ec41470_6787_1g1_97 (Nat.add ec41470_6787_1g1_39 ec41470_6787_1g1_47) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_6787_1g1_69 (nat_lit 0) (ec41470_6787_1g1_22 ec41470_6787_1g1_0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec41470_6787_1g1_108) (ec41470_6787_1g1_107 ec41470_6787_1g1_0 ec41470_6787_1g1_69 ec41470_6787_1g1_35 ec41470_6787_1g1_105) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_6787_1g1_108 ec41470_6787_1g1_39 ec41470_6787_1g1_47 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_6787_1g1_108 ec41470_6787_1g1_34 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_6787_1g1_108 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_6787_1g1_21 (nat_lit 0) ec41470_6787_1g1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec41470_6787_1g1_108) (ec41470_6787_1g1_106 (nat_lit 1) ec41470_6787_1g1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_6787_1g1_171) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_6787_1g1_108 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec41470_6787_1g1_21) ec41470_6787_1g1_69 ec41470_6787_1g1_32 ec41470_6787_1g1_33 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_6787_1g1_108 ec41470_6787_1g1_21 ec41470_6787_1g1_29 (nat_lit 10000000000) (ec41470_6787_1g1_107 (nat_lit 1) ec41470_6787_1g1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_6787_1g1_171)) (ec41470_6787_1g1_106 ec41470_6787_1g1_0 ec41470_6787_1g1_69 ec41470_6787_1g1_35 ec41470_6787_1g1_105) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec41470_6787_1g1_69 ec41470_6787_1g1_21 Bool.false (nat_lit 10000000000) (nat_lit 0) ec41470_6787_1g1_65)))

private theorem ec41470_6787_1g1_225 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_6787_1g1_16 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_6787_1g1_69 (ec41470_6787_1g1_16 p) ec41470_6787_1g1_224 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1

private theorem ec41470_6787_1g1_226 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12070996) ec41470_6787_1g1_70 (ec41470_6787_1g1_204 p r) ec41470_6787_1g1_68 (ec41470_6787_1g1_202 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6787_1g1_208 p r ec41470_6787_1g1_68 (ec41470_6787_1g1_94 p) (ec41470_6787_1g1_202 p r) (ec41470_6787_1g1_209 p r)

private theorem ec41470_6787_1g1_227 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12070996) ec41470_6787_1g1_70 (ec41470_6787_1g1_204 p r) ec41470_6787_1g1_67 (ec41470_6787_1g1_200 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6787_1g1_208 p r ec41470_6787_1g1_67 (ec41470_6787_1g1_111 p r) (ec41470_6787_1g1_200 p r) (ec41470_6787_1g1_226 p r)

private theorem ec41470_6787_1g1_228 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12070996) ec41470_6787_1g1_70 (ec41470_6787_1g1_204 p r) ec41470_6787_1g1_66 (ec41470_6787_1g1_198 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6787_1g1_208 p r ec41470_6787_1g1_66 (ec41470_6787_1g1_13 p) (ec41470_6787_1g1_198 p r) (ec41470_6787_1g1_227 p r)

private theorem ec41470_6787_1g1_229 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12070996) ec41470_6787_1g1_70 (ec41470_6787_1g1_204 p r) ec41470_6787_1g1_64 (ec41470_6787_1g1_196 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6787_1g1_208 p r ec41470_6787_1g1_64 (ec41470_6787_1g1_56 p) (ec41470_6787_1g1_196 p r) (ec41470_6787_1g1_228 p r)

private theorem ec41470_6787_1g1_230 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12070996) ec41470_6787_1g1_70 (ec41470_6787_1g1_204 p r) ec41470_6787_1g1_63 (ec41470_6787_1g1_194 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6787_1g1_208 p r ec41470_6787_1g1_63 ec41470_6787_1g1_72 (ec41470_6787_1g1_194 p r) (ec41470_6787_1g1_229 p r)

private theorem ec41470_6787_1g1_231 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12070996) ec41470_6787_1g1_70 (ec41470_6787_1g1_204 p r) ec41470_6787_1g1_62 (ec41470_6787_1g1_192 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6787_1g1_208 p r ec41470_6787_1g1_62 (ec41470_6787_1g1_27 p) (ec41470_6787_1g1_192 p r) (ec41470_6787_1g1_230 p r)

private theorem ec41470_6787_1g1_233 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12070996) ec41470_6787_1g1_70 (ec41470_6787_1g1_204 p r) ec41470_6787_1g1_59 (ec41470_6787_1g1_190 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6787_1g1_208 p r ec41470_6787_1g1_59 ec41470_6787_1g1_10 (ec41470_6787_1g1_190 p r) (ec41470_6787_1g1_231 p r)

private theorem ec41470_6787_1g1_236 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12070996) ec41470_6787_1g1_70 (ec41470_6787_1g1_204 p r) ec41470_6787_1g1_53 (ec41470_6787_1g1_188 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6787_1g1_208 p r ec41470_6787_1g1_53 ec41470_6787_1g1_5 (ec41470_6787_1g1_188 p r) (ec41470_6787_1g1_233 p r)

private theorem ec41470_6787_1g1_238 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12070996) ec41470_6787_1g1_70 (ec41470_6787_1g1_204 p r)) ec41470_6787_1g1_5 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_6787_1g1_70 ec41470_6787_1g1_53) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6787_1g1_205 p r ec41470_6787_1g1_53 ec41470_6787_1g1_5 (ec41470_6787_1g1_188 p r) (ec41470_6787_1g1_233 p r)

private theorem ec41470_6787_1g1_241 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6787_1g1_207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec41470_6787_1g1_5) (Nat.mul (nat_lit 2) ec41470_6787_1g1_110) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6787_1g1_220 p r (nat_lit 2) (ec41470_6787_1g1_238 p r)

private theorem ec41470_6787_1g1_247 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12070996) ec41470_6787_1g1_70 (ec41470_6787_1g1_204 p r) ec41470_6787_1g1_51 (ec41470_6787_1g1_186 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6787_1g1_208 p r ec41470_6787_1g1_51 ec41470_6787_1g1_7 (ec41470_6787_1g1_186 p r) (ec41470_6787_1g1_236 p r)

private theorem ec41470_6787_1g1_251 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12070996) ec41470_6787_1g1_70 (ec41470_6787_1g1_204 p r) ec41470_6787_1g1_45 (ec41470_6787_1g1_181 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6787_1g1_208 p r ec41470_6787_1g1_45 ec41470_6787_1g1_8 (ec41470_6787_1g1_181 p r) (ec41470_6787_1g1_247 p r)

private theorem ec41470_6787_1g1_255 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12070996) ec41470_6787_1g1_70 (ec41470_6787_1g1_204 p r)) ec41470_6787_1g1_6 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_6787_1g1_70 ec41470_6787_1g1_42) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6787_1g1_205 p r ec41470_6787_1g1_42 ec41470_6787_1g1_6 (ec41470_6787_1g1_180 p r) (ec41470_6787_1g1_251 p r)

private theorem ec41470_6787_1g1_256 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12070996) ec41470_6787_1g1_70 (ec41470_6787_1g1_204 p r) ec41470_6787_1g1_42 (ec41470_6787_1g1_180 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6787_1g1_208 p r ec41470_6787_1g1_42 ec41470_6787_1g1_6 (ec41470_6787_1g1_180 p r) (ec41470_6787_1g1_251 p r)

private theorem ec41470_6787_1g1_257 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12070996) ec41470_6787_1g1_70 (ec41470_6787_1g1_204 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_6787_1g1_6) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_6787_1g1_70 ec41470_6787_1g1_42) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6787_1g1_206 p r ec41470_6787_1g1_42 ec41470_6787_1g1_6 (ec41470_6787_1g1_180 p r) (ec41470_6787_1g1_251 p r)

private theorem ec41470_6787_1g1_261 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6787_1g1_207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec41470_6787_1g1_5) ec41470_6787_1g1_115 → @Eq Real ec41470_6787_1g1_6 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec41470_6787_1g1_5) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6787_1g1_207 p r) (Nat.add ec41470_6787_1g1_98 ec41470_6787_1g1_115) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6787_1g1_216 p r ec41470_6787_1g1_6 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec41470_6787_1g1_5) ec41470_6787_1g1_98 ec41470_6787_1g1_115 (ec41470_6787_1g1_257 p r)

private theorem ec41470_6787_1g1_264 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12070996) ec41470_6787_1g1_70 (ec41470_6787_1g1_204 p r) ec41470_6787_1g1_40 (ec41470_6787_1g1_175 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6787_1g1_208 p r ec41470_6787_1g1_40 ec41470_6787_1g1_9 (ec41470_6787_1g1_175 p r) (ec41470_6787_1g1_256 p r)

private theorem ec41470_6787_1g1_269 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12070996) ec41470_6787_1g1_70 (ec41470_6787_1g1_204 p r)) (ec41470_6787_1g1_61 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_6787_1g1_70 ec41470_6787_1g1_37) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6787_1g1_205 p r ec41470_6787_1g1_37 (ec41470_6787_1g1_61 p) (ec41470_6787_1g1_168 p r) (ec41470_6787_1g1_264 p r)

private theorem ec41470_6787_1g1_270 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6787_1g1_207 p r) ec41470_6787_1g1_6 ec41470_6787_1g1_99 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6787_1g1_207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_6787_1g1_61 p) ec41470_6787_1g1_6) (Nat.add ec41470_6787_1g1_92 ec41470_6787_1g1_99) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6787_1g1_217 p r (ec41470_6787_1g1_61 p) ec41470_6787_1g1_6 ec41470_6787_1g1_92 ec41470_6787_1g1_99 (ec41470_6787_1g1_269 p r)

private theorem ec41470_6787_1g1_317 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_6787_1g1_6 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec41470_6787_1g1_5) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6787_1g1_207 p r) (Nat.add ec41470_6787_1g1_98 ec41470_6787_1g1_115) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6787_1g1_261 p r (ec41470_6787_1g1_241 p r)

private theorem ec41470_6787_1g1_318 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6787_1g1_207 p r) (Nat.add ec41470_6787_1g1_98 ec41470_6787_1g1_115) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6787_1g1_317 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 4) (nat_lit 2) (nat_lit 2) ((by decide +kernel)))

private theorem ec41470_6787_1g1_333 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6787_1g1_207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_6787_1g1_61 p) ec41470_6787_1g1_6) (Nat.add ec41470_6787_1g1_92 ec41470_6787_1g1_99) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6787_1g1_270 p r (ec41470_6787_1g1_255 p r)

private theorem ec41470_6787_1g1_336 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_6787_1g1_94 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_6787_1g1_61 p) ec41470_6787_1g1_6) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6787_1g1_207 p r) (Nat.add ec41470_6787_1g1_133 ec41470_6787_1g1_140) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6787_1g1_216 p r (ec41470_6787_1g1_94 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_6787_1g1_61 p) ec41470_6787_1g1_6) ec41470_6787_1g1_133 ec41470_6787_1g1_140 (ec41470_6787_1g1_206 p r ec41470_6787_1g1_68 (ec41470_6787_1g1_94 p) (ec41470_6787_1g1_202 p r) (ec41470_6787_1g1_209 p r)) (ec41470_6787_1g1_333 p r)

private theorem ec41470_6787_1g1_337 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6787_1g1_207 p r) (Nat.add ec41470_6787_1g1_133 ec41470_6787_1g1_140) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6787_1g1_336 p r ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_6787_1g1_90 p) (ec41470_6787_1g1_57 p) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec41470_6787_1g1_50 (ec41470_6787_1g1_57 p) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 4))) ((by decide +kernel))).1 ((ec41470_6787_1g1_44 p).1 (ec41470_6787_1g1_225 p)))

private theorem ec41470_6894_1g1_11 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_6894_1g1_2 p) n)) (@LT.lt Real Real.instLT (ec41470_6894_1g1_2 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_6894_1g1_2 p) n)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec41470_6894_1g1_2 p)

private theorem ec41470_6894_1g1_22 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_6894_1g1_2 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_6894_1g1_2 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_6894_1g1_2 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_6894_1g1_2 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_6894_1g1_2 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_6894_1g1_2 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_6894_1g1_2 p) → @LE.le Real Real.instLE (ec41470_6894_1g1_2 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_6894_1g1_2 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec41470_6894_1g1_2 p)

private theorem ec41470_6894_1g1_27 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2.2.2.2.2.2.1

private theorem ec41470_6894_1g1_38 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_6894_1g1_19 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_6894_1g1_19 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_6894_1g1_19 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_6894_1g1_19 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_6894_1g1_19 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_6894_1g1_19 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_6894_1g1_19 p) → @LE.le Real Real.instLE (ec41470_6894_1g1_19 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_6894_1g1_19 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec41470_6894_1g1_19 p)

private theorem ec41470_6894_1g1_53 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_6894_1g1_2 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_6894_1g1_2 p) ec41470_6894_1g1_20)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_6894_1g1_2 p) ec41470_6894_1g1_20)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_6894_1g1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_6894_1g1_2 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_6894_1g1_2 p) → @LE.le Real Real.instLE (ec41470_6894_1g1_2 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_6894_1g1_2 p) ec41470_6894_1g1_20) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_6894_1g1_22 p ec41470_6894_1g1_20 ((by decide +kernel))).2

private theorem ec41470_6894_1g1_54 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_6894_1g1_2 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_6894_1g1_2 p) ec41470_6894_1g1_17)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_6894_1g1_2 p) ec41470_6894_1g1_17)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_6894_1g1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_6894_1g1_2 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_6894_1g1_2 p) → @LE.le Real Real.instLE (ec41470_6894_1g1_2 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_6894_1g1_2 p) ec41470_6894_1g1_17) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_6894_1g1_22 p ec41470_6894_1g1_17 ((by decide +kernel))).2

private theorem ec41470_6894_1g1_57 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_6894_1g1_19 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_6894_1g1_19 p) ec41470_6894_1g1_24)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_6894_1g1_19 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_6894_1g1_19 p) ec41470_6894_1g1_24)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_6894_1g1_19 p) ec41470_6894_1g1_24)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_6894_1g1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_6894_1g1_19 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_6894_1g1_19 p) → @LE.le Real Real.instLE (ec41470_6894_1g1_19 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_6894_1g1_19 p) ec41470_6894_1g1_24) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_6894_1g1_38 p ec41470_6894_1g1_24 ((by decide +kernel))

private theorem ec41470_6894_1g1_59 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_6894_1g1_19 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_6894_1g1_19 p) ec41470_6894_1g1_24)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_6894_1g1_19 p) ec41470_6894_1g1_24)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_6894_1g1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_6894_1g1_19 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_6894_1g1_19 p) → @LE.le Real Real.instLE (ec41470_6894_1g1_19 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_6894_1g1_19 p) ec41470_6894_1g1_24) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_6894_1g1_57 p).2

private theorem ec41470_6894_1g1_60 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_6894_1g1_19 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_6894_1g1_19 p) ec41470_6894_1g1_23)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_6894_1g1_19 p) ec41470_6894_1g1_23)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_6894_1g1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_6894_1g1_19 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_6894_1g1_19 p) → @LE.le Real Real.instLE (ec41470_6894_1g1_19 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_6894_1g1_19 p) ec41470_6894_1g1_23) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_6894_1g1_38 p ec41470_6894_1g1_23 ((by decide +kernel))).2

private theorem ec41470_6894_1g1_82 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec41470_6894_1g1_66 ec41470_6894_1g1_15) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec41470_6894_1g1_15) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec41470_6894_1g1_15) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec41470_6894_1g1_66 ec41470_6894_1g1_15 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec41470_6894_1g1_95 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_6894_1g1_69 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_6894_1g1_70 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_6894_1g1_69 p) (ec41470_6894_1g1_70 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_6894_1g1_69 p) → @LT.lt Real Real.instLT (ec41470_6894_1g1_70 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_6894_1g1_69 p) (ec41470_6894_1g1_70 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_6894_1g1_69 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_6894_1g1_70 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_6894_1g1_69 p) (ec41470_6894_1g1_70 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_6894_1g1_69 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_6894_1g1_70 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_6894_1g1_69 p) (ec41470_6894_1g1_70 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_6894_1g1_69 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_6894_1g1_70 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_6894_1g1_69 p) (ec41470_6894_1g1_70 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_6894_1g1_69 p) → @LE.le Real Real.instLE (ec41470_6894_1g1_70 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_6894_1g1_69 p) (ec41470_6894_1g1_70 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_6894_1g1_69 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_6894_1g1_70 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_6894_1g1_69 p) (ec41470_6894_1g1_70 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_6894_1g1_69 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_6894_1g1_70 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_6894_1g1_69 p) (ec41470_6894_1g1_70 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_6894_1g1_69 p) → @LE.le Real Real.instLE (ec41470_6894_1g1_69 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_6894_1g1_69 p) (ec41470_6894_1g1_70 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_6894_1g1_70 p) → @LE.le Real Real.instLE (ec41470_6894_1g1_70 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_6894_1g1_69 p) (ec41470_6894_1g1_70 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_6894_1g1_69 p) (ec41470_6894_1g1_70 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_6894_1g1_69 p) (ec41470_6894_1g1_70 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_6894_1g1_69 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_6894_1g1_70 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_6894_1g1_69 p) (ec41470_6894_1g1_70 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_6894_1g1_69 p) (ec41470_6894_1g1_70 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_6894_1g1_69 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_6894_1g1_70 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_6894_1g1_69 p) (ec41470_6894_1g1_70 p)

private theorem ec41470_6894_1g1_100 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_6894_1g1_69 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_6894_1g1_70 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_6894_1g1_69 p) (ec41470_6894_1g1_70 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_6894_1g1_69 p) → @LE.le Real Real.instLE (ec41470_6894_1g1_70 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_6894_1g1_69 p) (ec41470_6894_1g1_70 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_6894_1g1_69 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_6894_1g1_70 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_6894_1g1_69 p) (ec41470_6894_1g1_70 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_6894_1g1_69 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_6894_1g1_70 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_6894_1g1_69 p) (ec41470_6894_1g1_70 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_6894_1g1_69 p) → @LE.le Real Real.instLE (ec41470_6894_1g1_69 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_6894_1g1_69 p) (ec41470_6894_1g1_70 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_6894_1g1_70 p) → @LE.le Real Real.instLE (ec41470_6894_1g1_70 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_6894_1g1_69 p) (ec41470_6894_1g1_70 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_6894_1g1_69 p) (ec41470_6894_1g1_70 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_6894_1g1_69 p) (ec41470_6894_1g1_70 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_6894_1g1_69 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_6894_1g1_70 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_6894_1g1_69 p) (ec41470_6894_1g1_70 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_6894_1g1_69 p) (ec41470_6894_1g1_70 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_6894_1g1_69 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_6894_1g1_70 p)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_6894_1g1_95 p).2.2.2.2

private theorem ec41470_6894_1g1_106 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec41470_6894_1g1_64 (ec41470_6894_1g1_73 p)) (ec41470_6894_1g1_73 p) Bool.false (nat_lit 4) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec41470_6894_1g1_64 (ec41470_6894_1g1_73 p) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 4))

private theorem ec41470_6894_1g1_127 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_6894_1g1_108 p) → @LE.le Real Real.instLE (ec41470_6894_1g1_5 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_6894_1g1_108 p) (ec41470_6894_1g1_5 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_6894_1g1_108 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_6894_1g1_5 p r) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_6894_1g1_108 p) (ec41470_6894_1g1_5 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_6894_1g1_108 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_6894_1g1_5 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_6894_1g1_108 p) (ec41470_6894_1g1_5 p r))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_6894_1g1_108 p) → @LE.le Real Real.instLE (ec41470_6894_1g1_108 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_6894_1g1_108 p) (ec41470_6894_1g1_5 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_6894_1g1_5 p r) → @LE.le Real Real.instLE (ec41470_6894_1g1_5 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_6894_1g1_108 p) (ec41470_6894_1g1_5 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_6894_1g1_108 p) (ec41470_6894_1g1_5 p r)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_6894_1g1_108 p) (ec41470_6894_1g1_5 p r))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_6894_1g1_108 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_6894_1g1_5 p r)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_6894_1g1_108 p) (ec41470_6894_1g1_5 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_6894_1g1_108 p) (ec41470_6894_1g1_5 p r))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_6894_1g1_108 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_6894_1g1_5 p r))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_6894_1g1_108 p) (ec41470_6894_1g1_5 p r)).2.2.2.2.2

private theorem ec41470_6894_1g1_133 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_6894_1g1_14 ec41470_6894_1g1_119 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_6894_1g1_14 ec41470_6894_1g1_119) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_6894_1g1_14 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec41470_6894_1g1_14 ec41470_6894_1g1_119

private theorem ec41470_6894_1g1_134 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_6894_1g1_14 ec41470_6894_1g1_119 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_6894_1g1_14 ec41470_6894_1g1_119) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_6894_1g1_14 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec41470_6894_1g1_14 ec41470_6894_1g1_119

private theorem ec41470_6894_1g1_135 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_6894_1g1_14 ec41470_6894_1g1_119 ec41470_6894_1g1_14 ec41470_6894_1g1_119 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec41470_6894_1g1_14 ec41470_6894_1g1_119

private theorem ec41470_6894_1g1_164 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec41470_6894_1g1_18 (ec41470_6894_1g1_163 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec41470_6894_1g1_18 (ec41470_6894_1g1_163 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_6894_1g1_18 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 20) ec41470_6894_1g1_18 (ec41470_6894_1g1_163 p)

private theorem ec41470_6894_1g1_165 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec41470_6894_1g1_18 (ec41470_6894_1g1_163 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec41470_6894_1g1_18 (ec41470_6894_1g1_163 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_6894_1g1_18 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 20) ec41470_6894_1g1_18 (ec41470_6894_1g1_163 p)

private theorem ec41470_6894_1g1_166 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec41470_6894_1g1_18 (ec41470_6894_1g1_163 p) ec41470_6894_1g1_18 (ec41470_6894_1g1_163 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 20) ec41470_6894_1g1_18 (ec41470_6894_1g1_163 p)

private theorem ec41470_6894_1g1_208 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_6894_1g1_14 ec41470_6894_1g1_119 ec41470_6894_1g1_3 ec41470_6894_1g1_45 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec41470_6894_1g1_14 ec41470_6894_1g1_119 ec41470_6894_1g1_3 ec41470_6894_1g1_87 ec41470_6894_1g1_45 ec41470_6894_1g1_135

private theorem ec41470_6894_1g1_218 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec41470_6894_1g1_18 (ec41470_6894_1g1_163 p) ec41470_6894_1g1_1 (ec41470_6894_1g1_121 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 20) ec41470_6894_1g1_18 (ec41470_6894_1g1_163 p) ec41470_6894_1g1_1 (ec41470_6894_1g1_73 p) (ec41470_6894_1g1_121 p) (ec41470_6894_1g1_166 p)

private theorem ec41470_6894_1g1_246 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17466108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17466108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17466108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_6894_1g1_90 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r)

private theorem ec41470_6894_1g1_247 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17466108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17466108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17466108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_6894_1g1_90 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r)

private theorem ec41470_6894_1g1_248 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r)

private theorem ec41470_6894_1g1_249 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17466108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17466108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17466108) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r)

private theorem ec41470_6894_1g1_251 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_6894_1g1_250 p r)

private theorem ec41470_6894_1g1_252 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_6894_1g1_250 p r)

private theorem ec41470_6894_1g1_253 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec41470_6894_1g1_250 p r)

private theorem ec41470_6894_1g1_254 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec41470_6894_1g1_250 p r)

private theorem ec41470_6894_1g1_255 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_6894_1g1_250 p r)

private theorem ec41470_6894_1g1_256 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_6894_1g1_250 p r)

private theorem ec41470_6894_1g1_257 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec41470_6894_1g1_250 p r)

private theorem ec41470_6894_1g1_258 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_6894_1g1_250 p r)

private theorem ec41470_6894_1g1_259 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_6894_1g1_250 p r)

private theorem ec41470_6894_1g1_260 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_6894_1g1_250 p r)

private theorem ec41470_6894_1g1_261 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_6894_1g1_16 p)) ec41470_6894_1g1_122 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec41470_6894_1g1_16 p))) (Nat.mul n ec41470_6894_1g1_122) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_252 p r (ec41470_6894_1g1_16 p) ec41470_6894_1g1_122

private theorem ec41470_6894_1g1_262 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) (ec41470_6894_1g1_37 p) ec41470_6894_1g1_146 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec41470_6894_1g1_37 p)) (Nat.mul n ec41470_6894_1g1_146) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_251 p r (ec41470_6894_1g1_37 p) ec41470_6894_1g1_146

private theorem ec41470_6894_1g1_265 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_6894_1g1_87 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec41470_6894_1g1_14 ec41470_6894_1g1_119 (Nat.add ec41470_6894_1g1_50 ec41470_6894_1g1_68) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_6894_1g1_87 (nat_lit 0) (ec41470_6894_1g1_30 ec41470_6894_1g1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec41470_6894_1g1_132) (ec41470_6894_1g1_133 ec41470_6894_1g1_3 ec41470_6894_1g1_87 ec41470_6894_1g1_45 ec41470_6894_1g1_135) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_6894_1g1_132 ec41470_6894_1g1_50 ec41470_6894_1g1_68 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_6894_1g1_132 ec41470_6894_1g1_42 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_6894_1g1_132 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_6894_1g1_25 (nat_lit 0) ec41470_6894_1g1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec41470_6894_1g1_132) (ec41470_6894_1g1_134 (nat_lit 1) ec41470_6894_1g1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_6894_1g1_208) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_6894_1g1_132 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec41470_6894_1g1_25) ec41470_6894_1g1_87 ec41470_6894_1g1_39 ec41470_6894_1g1_43 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_6894_1g1_132 ec41470_6894_1g1_25 ec41470_6894_1g1_32 (nat_lit 10000000000) (ec41470_6894_1g1_133 (nat_lit 1) ec41470_6894_1g1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_6894_1g1_208)) (ec41470_6894_1g1_134 ec41470_6894_1g1_3 ec41470_6894_1g1_87 ec41470_6894_1g1_45 ec41470_6894_1g1_135) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec41470_6894_1g1_87 ec41470_6894_1g1_25 Bool.false (nat_lit 10000000000) (nat_lit 0) ec41470_6894_1g1_82)))

private theorem ec41470_6894_1g1_266 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_6894_1g1_19 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_6894_1g1_87 (ec41470_6894_1g1_19 p) ec41470_6894_1g1_265 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1

private theorem ec41470_6894_1g1_267 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_6894_1g1_2 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_6894_1g1_19 p) (ec41470_6894_1g1_2 p) (ec41470_6894_1g1_266 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_6894_1g1_2 p) (ec41470_6894_1g1_19 p) (ec41470_6894_1g1_27 p))

private theorem ec41470_6894_1g1_268 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r) ec41470_6894_1g1_88 (ec41470_6894_1g1_243 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_249 p r ec41470_6894_1g1_88 (ec41470_6894_1g1_74 p) (ec41470_6894_1g1_243 p r) (ec41470_6894_1g1_248 p r)

private theorem ec41470_6894_1g1_269 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_6894_1g1_69 p) (ec41470_6894_1g1_70 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_6894_1g1_95 p).1 ((ec41470_6894_1g1_54 p).1 (ec41470_6894_1g1_267 p)) ((ec41470_6894_1g1_53 p).1 (ec41470_6894_1g1_267 p))

private theorem ec41470_6894_1g1_270 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r) ec41470_6894_1g1_86 (ec41470_6894_1g1_241 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_249 p r ec41470_6894_1g1_86 ec41470_6894_1g1_89 (ec41470_6894_1g1_241 p r) (ec41470_6894_1g1_268 p r)

private theorem ec41470_6894_1g1_271 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r) ec41470_6894_1g1_85 (ec41470_6894_1g1_239 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_249 p r ec41470_6894_1g1_85 (ec41470_6894_1g1_75 p) (ec41470_6894_1g1_239 p r) (ec41470_6894_1g1_270 p r)

private theorem ec41470_6894_1g1_272 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r) ec41470_6894_1g1_84 (ec41470_6894_1g1_237 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_249 p r ec41470_6894_1g1_84 (ec41470_6894_1g1_110 p) (ec41470_6894_1g1_237 p r) (ec41470_6894_1g1_271 p r)

private theorem ec41470_6894_1g1_273 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r) ec41470_6894_1g1_83 (ec41470_6894_1g1_235 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_249 p r ec41470_6894_1g1_83 ec41470_6894_1g1_7 (ec41470_6894_1g1_235 p r) (ec41470_6894_1g1_272 p r)

private theorem ec41470_6894_1g1_274 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r)) (ec41470_6894_1g1_37 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_6894_1g1_90 ec41470_6894_1g1_81) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_246 p r ec41470_6894_1g1_81 (ec41470_6894_1g1_37 p) (ec41470_6894_1g1_233 p r) (ec41470_6894_1g1_273 p r)

private theorem ec41470_6894_1g1_275 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r) ec41470_6894_1g1_81 (ec41470_6894_1g1_233 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_249 p r ec41470_6894_1g1_81 (ec41470_6894_1g1_37 p) (ec41470_6894_1g1_233 p r) (ec41470_6894_1g1_273 p r)

private theorem ec41470_6894_1g1_276 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) (ec41470_6894_1g1_110 p) ec41470_6894_1g1_154 → @Eq Real (ec41470_6894_1g1_110 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_6894_1g1_75 p) (ec41470_6894_1g1_74 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_205 ec41470_6894_1g1_154) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_259 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_6894_1g1_75 p) (ec41470_6894_1g1_74 p)) (ec41470_6894_1g1_110 p) ec41470_6894_1g1_205 ec41470_6894_1g1_154 (ec41470_6894_1g1_253 p r (ec41470_6894_1g1_75 p) (ec41470_6894_1g1_74 p) ec41470_6894_1g1_157 ec41470_6894_1g1_161 (ec41470_6894_1g1_247 p r ec41470_6894_1g1_85 (ec41470_6894_1g1_75 p) (ec41470_6894_1g1_239 p r) (ec41470_6894_1g1_270 p r)) (ec41470_6894_1g1_247 p r ec41470_6894_1g1_88 (ec41470_6894_1g1_74 p) (ec41470_6894_1g1_243 p r) (ec41470_6894_1g1_248 p r)))

private theorem ec41470_6894_1g1_277 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) ec41470_6894_1g1_9 ec41470_6894_1g1_139 → @Eq Real ec41470_6894_1g1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_6894_1g1_7) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_155 ec41470_6894_1g1_139) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_259 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_6894_1g1_7) ec41470_6894_1g1_9 ec41470_6894_1g1_155 ec41470_6894_1g1_139 (ec41470_6894_1g1_252 p r ec41470_6894_1g1_7 ec41470_6894_1g1_151 (nat_lit 10) (ec41470_6894_1g1_247 p r ec41470_6894_1g1_83 ec41470_6894_1g1_7 (ec41470_6894_1g1_235 p r) (ec41470_6894_1g1_272 p r)))

private theorem ec41470_6894_1g1_278 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 214) (ec41470_6894_1g1_37 p)) (Nat.mul (nat_lit 214) ec41470_6894_1g1_146) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_262 p r (nat_lit 214) (ec41470_6894_1g1_274 p r)

private theorem ec41470_6894_1g1_279 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec41470_6894_1g1_37 p)) (Nat.mul (nat_lit 3) ec41470_6894_1g1_146) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_262 p r (nat_lit 3) (ec41470_6894_1g1_274 p r)

private theorem ec41470_6894_1g1_280 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) (ec41470_6894_1g1_16 p) ec41470_6894_1g1_120 → @Eq Real (ec41470_6894_1g1_16 p) (ec41470_6894_1g1_37 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_147 ec41470_6894_1g1_120) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_259 p r (ec41470_6894_1g1_37 p) (ec41470_6894_1g1_16 p) ec41470_6894_1g1_147 ec41470_6894_1g1_120 (ec41470_6894_1g1_247 p r ec41470_6894_1g1_81 (ec41470_6894_1g1_37 p) (ec41470_6894_1g1_233 p r) (ec41470_6894_1g1_273 p r))

private theorem ec41470_6894_1g1_281 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r)) ec41470_6894_1g1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_6894_1g1_90 ec41470_6894_1g1_80) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_246 p r ec41470_6894_1g1_80 ec41470_6894_1g1_12 (ec41470_6894_1g1_232 p r) (ec41470_6894_1g1_275 p r)

private theorem ec41470_6894_1g1_282 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r) ec41470_6894_1g1_80 (ec41470_6894_1g1_232 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_249 p r ec41470_6894_1g1_80 ec41470_6894_1g1_12 (ec41470_6894_1g1_232 p r) (ec41470_6894_1g1_275 p r)

private theorem ec41470_6894_1g1_283 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_6894_1g1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_6894_1g1_90 ec41470_6894_1g1_80) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_247 p r ec41470_6894_1g1_80 ec41470_6894_1g1_12 (ec41470_6894_1g1_232 p r) (ec41470_6894_1g1_275 p r)

private theorem ec41470_6894_1g1_284 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_6894_1g1_12)) (Nat.mul (nat_lit 10) ec41470_6894_1g1_142) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_252 p r ec41470_6894_1g1_12 ec41470_6894_1g1_142 (nat_lit 10) (ec41470_6894_1g1_283 p r)

private theorem ec41470_6894_1g1_285 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec41470_6894_1g1_12) (Nat.mul (nat_lit 2) ec41470_6894_1g1_143) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_251 p r ec41470_6894_1g1_12 ec41470_6894_1g1_143 (nat_lit 2) (ec41470_6894_1g1_281 p r)

private theorem ec41470_6894_1g1_286 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r) ec41470_6894_1g1_77 (ec41470_6894_1g1_230 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_249 p r ec41470_6894_1g1_77 (ec41470_6894_1g1_78 p) (ec41470_6894_1g1_230 p r) (ec41470_6894_1g1_282 p r)

private theorem ec41470_6894_1g1_287 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_6894_1g1_78 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_6894_1g1_90 ec41470_6894_1g1_77) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_247 p r ec41470_6894_1g1_77 (ec41470_6894_1g1_78 p) (ec41470_6894_1g1_230 p r) (ec41470_6894_1g1_282 p r)

private theorem ec41470_6894_1g1_288 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r)) (ec41470_6894_1g1_78 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_6894_1g1_90 ec41470_6894_1g1_77) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_246 p r ec41470_6894_1g1_77 (ec41470_6894_1g1_78 p) (ec41470_6894_1g1_230 p r) (ec41470_6894_1g1_282 p r)

private theorem ec41470_6894_1g1_289 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_6894_1g1_9) ec41470_6894_1g1_138 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_6894_1g1_28 ec41470_6894_1g1_9)) (Nat.add ec41470_6894_1g1_144 ec41470_6894_1g1_138) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_253 p r ec41470_6894_1g1_28 ec41470_6894_1g1_9 ec41470_6894_1g1_144 ec41470_6894_1g1_138 (ec41470_6894_1g1_284 p r)

private theorem ec41470_6894_1g1_290 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) ec41470_6894_1g1_12 ec41470_6894_1g1_143 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_6894_1g1_78 p) ec41470_6894_1g1_12) (Nat.add ec41470_6894_1g1_141 ec41470_6894_1g1_143) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_257 p r (ec41470_6894_1g1_78 p) ec41470_6894_1g1_12 ec41470_6894_1g1_141 ec41470_6894_1g1_143 (ec41470_6894_1g1_288 p r)

private theorem ec41470_6894_1g1_291 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 214) (ec41470_6894_1g1_37 p)) ec41470_6894_1g1_148 → @Eq Real (ec41470_6894_1g1_78 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 214) (ec41470_6894_1g1_37 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_140 ec41470_6894_1g1_148) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_254 p r (ec41470_6894_1g1_78 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 214) (ec41470_6894_1g1_37 p)) ec41470_6894_1g1_140 ec41470_6894_1g1_148 (ec41470_6894_1g1_287 p r)

private theorem ec41470_6894_1g1_292 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_6894_1g1_9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_6894_1g1_90 ec41470_6894_1g1_72) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_247 p r ec41470_6894_1g1_72 ec41470_6894_1g1_9 (ec41470_6894_1g1_228 p r) (ec41470_6894_1g1_286 p r)

private theorem ec41470_6894_1g1_293 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r)) ec41470_6894_1g1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_6894_1g1_90 ec41470_6894_1g1_72) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_246 p r ec41470_6894_1g1_72 ec41470_6894_1g1_9 (ec41470_6894_1g1_228 p r) (ec41470_6894_1g1_286 p r)

private theorem ec41470_6894_1g1_294 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r) ec41470_6894_1g1_72 (ec41470_6894_1g1_228 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_249 p r ec41470_6894_1g1_72 ec41470_6894_1g1_9 (ec41470_6894_1g1_228 p r) (ec41470_6894_1g1_286 p r)

private theorem ec41470_6894_1g1_295 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_6894_1g1_10) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_6894_1g1_90 ec41470_6894_1g1_65) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_247 p r ec41470_6894_1g1_65 ec41470_6894_1g1_10 (ec41470_6894_1g1_226 p r) (ec41470_6894_1g1_294 p r)

private theorem ec41470_6894_1g1_296 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r) ec41470_6894_1g1_65 (ec41470_6894_1g1_226 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_249 p r ec41470_6894_1g1_65 ec41470_6894_1g1_10 (ec41470_6894_1g1_226 p r) (ec41470_6894_1g1_294 p r)

private theorem ec41470_6894_1g1_297 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r)) ec41470_6894_1g1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_6894_1g1_90 ec41470_6894_1g1_65) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_246 p r ec41470_6894_1g1_65 ec41470_6894_1g1_10 (ec41470_6894_1g1_226 p r) (ec41470_6894_1g1_294 p r)

private theorem ec41470_6894_1g1_298 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE ec41470_6894_1g1_89 (ec41470_6894_1g1_37 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_158 ec41470_6894_1g1_146) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_255 p r ec41470_6894_1g1_89 (ec41470_6894_1g1_37 p) ec41470_6894_1g1_158 ec41470_6894_1g1_146 (ec41470_6894_1g1_247 p r ec41470_6894_1g1_86 ec41470_6894_1g1_89 (ec41470_6894_1g1_241 p r) (ec41470_6894_1g1_268 p r)) (ec41470_6894_1g1_274 p r)

private theorem ec41470_6894_1g1_299 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec41470_6894_1g1_12) ec41470_6894_1g1_145 → @Eq Real ec41470_6894_1g1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec41470_6894_1g1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_131 ec41470_6894_1g1_145) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_254 p r ec41470_6894_1g1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec41470_6894_1g1_12) ec41470_6894_1g1_131 ec41470_6894_1g1_145 (ec41470_6894_1g1_295 p r)

private theorem ec41470_6894_1g1_300 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r)) ec41470_6894_1g1_8 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_6894_1g1_90 ec41470_6894_1g1_61) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_246 p r ec41470_6894_1g1_61 ec41470_6894_1g1_8 (ec41470_6894_1g1_224 p r) (ec41470_6894_1g1_296 p r)

private theorem ec41470_6894_1g1_301 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_6894_1g1_8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_6894_1g1_90 ec41470_6894_1g1_61) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_247 p r ec41470_6894_1g1_61 ec41470_6894_1g1_8 (ec41470_6894_1g1_224 p r) (ec41470_6894_1g1_296 p r)

private theorem ec41470_6894_1g1_302 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r) ec41470_6894_1g1_61 (ec41470_6894_1g1_224 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_249 p r ec41470_6894_1g1_61 ec41470_6894_1g1_8 (ec41470_6894_1g1_224 p r) (ec41470_6894_1g1_296 p r)

private theorem ec41470_6894_1g1_303 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_158 ec41470_6894_1g1_146) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_298 p r (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec41470_6894_1g1_87 (ec41470_6894_1g1_19 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 ec41470_6894_1g1_265)

private theorem ec41470_6894_1g1_304 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) ec41470_6894_1g1_89 ec41470_6894_1g1_159 → @Eq Real ec41470_6894_1g1_89 ec41470_6894_1g1_8 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_129 ec41470_6894_1g1_159) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_259 p r ec41470_6894_1g1_8 ec41470_6894_1g1_89 ec41470_6894_1g1_129 ec41470_6894_1g1_159 (ec41470_6894_1g1_301 p r)

private theorem ec41470_6894_1g1_305 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_6894_1g1_79 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_6894_1g1_90 ec41470_6894_1g1_56) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_247 p r ec41470_6894_1g1_56 (ec41470_6894_1g1_79 p) (ec41470_6894_1g1_220 p r) (ec41470_6894_1g1_302 p r)

private theorem ec41470_6894_1g1_306 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r)) (ec41470_6894_1g1_79 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_6894_1g1_90 ec41470_6894_1g1_56) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_246 p r ec41470_6894_1g1_56 (ec41470_6894_1g1_79 p) (ec41470_6894_1g1_220 p r) (ec41470_6894_1g1_302 p r)

private theorem ec41470_6894_1g1_307 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r) ec41470_6894_1g1_56 (ec41470_6894_1g1_220 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_249 p r ec41470_6894_1g1_56 (ec41470_6894_1g1_79 p) (ec41470_6894_1g1_220 p r) (ec41470_6894_1g1_302 p r)

private theorem ec41470_6894_1g1_308 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_6894_1g1_110 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_6894_1g1_75 p) (ec41470_6894_1g1_74 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_205 ec41470_6894_1g1_154) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_276 p r (ec41470_6894_1g1_246 p r ec41470_6894_1g1_84 (ec41470_6894_1g1_110 p) (ec41470_6894_1g1_237 p r) (ec41470_6894_1g1_271 p r))

private theorem ec41470_6894_1g1_309 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.mul (Nat.succ (nat_lit 19199)) ec41470_6894_1g1_201) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_256 p r ec41470_6894_1g1_201 Bool.false (nat_lit 19199) (ec41470_6894_1g1_303 p r)

private theorem ec41470_6894_1g1_310 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) ec41470_6894_1g1_10 ec41470_6894_1g1_136 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_6894_1g1_79 p) ec41470_6894_1g1_10) (Nat.add ec41470_6894_1g1_124 ec41470_6894_1g1_136) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_257 p r (ec41470_6894_1g1_79 p) ec41470_6894_1g1_10 ec41470_6894_1g1_124 ec41470_6894_1g1_136 (ec41470_6894_1g1_306 p r)

private theorem ec41470_6894_1g1_311 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec41470_6894_1g1_37 p)) ec41470_6894_1g1_149 → @Eq Real (ec41470_6894_1g1_79 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec41470_6894_1g1_37 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_123 ec41470_6894_1g1_149) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_254 p r (ec41470_6894_1g1_79 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec41470_6894_1g1_37 p)) ec41470_6894_1g1_123 ec41470_6894_1g1_149 (ec41470_6894_1g1_305 p r)

private theorem ec41470_6894_1g1_312 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_6894_1g1_16 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_6894_1g1_90 ec41470_6894_1g1_52) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_247 p r ec41470_6894_1g1_52 (ec41470_6894_1g1_16 p) (ec41470_6894_1g1_216 p r) (ec41470_6894_1g1_307 p r)

private theorem ec41470_6894_1g1_313 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r) ec41470_6894_1g1_52 (ec41470_6894_1g1_216 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_249 p r ec41470_6894_1g1_52 (ec41470_6894_1g1_16 p) (ec41470_6894_1g1_216 p r) (ec41470_6894_1g1_307 p r)

private theorem ec41470_6894_1g1_314 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r)) (ec41470_6894_1g1_16 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_6894_1g1_90 ec41470_6894_1g1_52) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_246 p r ec41470_6894_1g1_52 (ec41470_6894_1g1_16 p) (ec41470_6894_1g1_216 p r) (ec41470_6894_1g1_307 p r)

private theorem ec41470_6894_1g1_315 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec41470_6894_1g1_16 p))) (Nat.mul (nat_lit 20) ec41470_6894_1g1_122) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_261 p r (nat_lit 20) (ec41470_6894_1g1_312 p r)

private theorem ec41470_6894_1g1_316 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec41470_6894_1g1_16 p))) (Nat.mul (nat_lit 200) ec41470_6894_1g1_122) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_261 p r (nat_lit 200) (ec41470_6894_1g1_312 p r)

private theorem ec41470_6894_1g1_317 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_6894_1g1_113 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_6894_1g1_90 ec41470_6894_1g1_46) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_247 p r ec41470_6894_1g1_46 (ec41470_6894_1g1_113 p) (ec41470_6894_1g1_209 p r) (ec41470_6894_1g1_313 p r)

private theorem ec41470_6894_1g1_318 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r)) (ec41470_6894_1g1_113 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_6894_1g1_90 ec41470_6894_1g1_46) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_246 p r ec41470_6894_1g1_46 (ec41470_6894_1g1_113 p) (ec41470_6894_1g1_209 p r) (ec41470_6894_1g1_313 p r)

private theorem ec41470_6894_1g1_319 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r) ec41470_6894_1g1_46 (ec41470_6894_1g1_209 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_249 p r ec41470_6894_1g1_46 (ec41470_6894_1g1_113 p) (ec41470_6894_1g1_209 p r) (ec41470_6894_1g1_313 p r)

private theorem ec41470_6894_1g1_320 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) (ec41470_6894_1g1_75 p) ec41470_6894_1g1_156 → @Eq Real (ec41470_6894_1g1_75 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec41470_6894_1g1_16 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_126 ec41470_6894_1g1_156) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_259 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec41470_6894_1g1_16 p)) (ec41470_6894_1g1_75 p) ec41470_6894_1g1_126 ec41470_6894_1g1_156 (ec41470_6894_1g1_315 p r)

private theorem ec41470_6894_1g1_321 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) (ec41470_6894_1g1_74 p) ec41470_6894_1g1_162 → @Eq Real (ec41470_6894_1g1_74 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec41470_6894_1g1_16 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_125 ec41470_6894_1g1_162) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_259 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec41470_6894_1g1_16 p)) (ec41470_6894_1g1_74 p) ec41470_6894_1g1_125 ec41470_6894_1g1_162 (ec41470_6894_1g1_316 p r)

private theorem ec41470_6894_1g1_322 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r) ec41470_6894_1g1_41 (ec41470_6894_1g1_203 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_249 p r ec41470_6894_1g1_41 ec41470_6894_1g1_71 (ec41470_6894_1g1_203 p r) (ec41470_6894_1g1_319 p r)

private theorem ec41470_6894_1g1_323 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r)) ec41470_6894_1g1_71 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_6894_1g1_90 ec41470_6894_1g1_41) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_246 p r ec41470_6894_1g1_41 ec41470_6894_1g1_71 (ec41470_6894_1g1_203 p r) (ec41470_6894_1g1_319 p r)

private theorem ec41470_6894_1g1_324 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_6894_1g1_71) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_6894_1g1_90 ec41470_6894_1g1_41) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_247 p r ec41470_6894_1g1_41 ec41470_6894_1g1_71 (ec41470_6894_1g1_203 p r) (ec41470_6894_1g1_319 p r)

private theorem ec41470_6894_1g1_325 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_6894_1g1_78 p) ec41470_6894_1g1_12) ec41470_6894_1g1_186 → @Eq Real (ec41470_6894_1g1_113 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_6894_1g1_78 p) ec41470_6894_1g1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_116 ec41470_6894_1g1_186) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_254 p r (ec41470_6894_1g1_113 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_6894_1g1_78 p) ec41470_6894_1g1_12) ec41470_6894_1g1_116 ec41470_6894_1g1_186 (ec41470_6894_1g1_317 p r)

private theorem ec41470_6894_1g1_326 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_205 ec41470_6894_1g1_154) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_308 p r ((ec41470_6894_1g1_100 p).2.2.2.2.2.2.1 (ec41470_6894_1g1_269 p))

private theorem ec41470_6894_1g1_327 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_6894_1g1_89 ec41470_6894_1g1_8 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_129 ec41470_6894_1g1_159) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_304 p r (ec41470_6894_1g1_246 p r ec41470_6894_1g1_86 ec41470_6894_1g1_89 (ec41470_6894_1g1_241 p r) (ec41470_6894_1g1_268 p r))

private theorem ec41470_6894_1g1_328 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_129 ec41470_6894_1g1_159) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_327 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec41470_6894_1g1_87 Bool.false (nat_lit 10000000000) (nat_lit 1) ec41470_6894_1g1_82)

private theorem ec41470_6894_1g1_329 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec41470_6894_1g1_71)) (Nat.mul (nat_lit 594) ec41470_6894_1g1_112) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_252 p r ec41470_6894_1g1_71 ec41470_6894_1g1_112 (nat_lit 594) (ec41470_6894_1g1_324 p r)

private theorem ec41470_6894_1g1_330 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec41470_6894_1g1_71) (Nat.mul (nat_lit 100) ec41470_6894_1g1_111) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_251 p r ec41470_6894_1g1_71 ec41470_6894_1g1_111 (nat_lit 100) (ec41470_6894_1g1_323 p r)

private theorem ec41470_6894_1g1_331 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) ec41470_6894_1g1_12 ec41470_6894_1g1_143 → @Eq Real ec41470_6894_1g1_12 ec41470_6894_1g1_71 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_112 ec41470_6894_1g1_143) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_259 p r ec41470_6894_1g1_71 ec41470_6894_1g1_12 ec41470_6894_1g1_112 ec41470_6894_1g1_143 (ec41470_6894_1g1_324 p r)

private theorem ec41470_6894_1g1_332 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r) ec41470_6894_1g1_36 (ec41470_6894_1g1_194 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_249 p r ec41470_6894_1g1_36 (ec41470_6894_1g1_21 p r) (ec41470_6894_1g1_194 p r) (ec41470_6894_1g1_322 p r)

private theorem ec41470_6894_1g1_333 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r)) (ec41470_6894_1g1_21 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_6894_1g1_90 ec41470_6894_1g1_36) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_246 p r ec41470_6894_1g1_36 (ec41470_6894_1g1_21 p r) (ec41470_6894_1g1_194 p r) (ec41470_6894_1g1_322 p r)

private theorem ec41470_6894_1g1_334 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_6894_1g1_21 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_6894_1g1_90 ec41470_6894_1g1_36) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_247 p r ec41470_6894_1g1_36 (ec41470_6894_1g1_21 p r) (ec41470_6894_1g1_194 p r) (ec41470_6894_1g1_322 p r)

private theorem ec41470_6894_1g1_335 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.mul (Nat.succ (nat_lit 6399)) ec41470_6894_1g1_214) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_256 p r ec41470_6894_1g1_214 Bool.false (nat_lit 6399) (ec41470_6894_1g1_326 p r)

private theorem ec41470_6894_1g1_336 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.mul (Nat.succ (nat_lit 19199)) ec41470_6894_1g1_191) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_256 p r ec41470_6894_1g1_191 Bool.false (nat_lit 19199) (ec41470_6894_1g1_328 p r)

private theorem ec41470_6894_1g1_337 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_6894_1g1_7) ec41470_6894_1g1_152 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec41470_6894_1g1_71) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_6894_1g1_7) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_118 ec41470_6894_1g1_152) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_255 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec41470_6894_1g1_71) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_6894_1g1_7) ec41470_6894_1g1_118 ec41470_6894_1g1_152 (ec41470_6894_1g1_329 p r)

private theorem ec41470_6894_1g1_338 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r) ec41470_6894_1g1_13 (ec41470_6894_1g1_160 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_249 p r ec41470_6894_1g1_13 (ec41470_6894_1g1_114 p) (ec41470_6894_1g1_160 p r) (ec41470_6894_1g1_332 p r)

private theorem ec41470_6894_1g1_339 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r)) (ec41470_6894_1g1_114 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_6894_1g1_90 ec41470_6894_1g1_13) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_246 p r ec41470_6894_1g1_13 (ec41470_6894_1g1_114 p) (ec41470_6894_1g1_160 p r) (ec41470_6894_1g1_332 p r)

private theorem ec41470_6894_1g1_340 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_6894_1g1_114 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_6894_1g1_90 ec41470_6894_1g1_13) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_247 p r ec41470_6894_1g1_13 (ec41470_6894_1g1_114 p) (ec41470_6894_1g1_160 p r) (ec41470_6894_1g1_332 p r)

private theorem ec41470_6894_1g1_341 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) (ec41470_6894_1g1_113 p) ec41470_6894_1g1_117 → @LE.le Real Real.instLE (ec41470_6894_1g1_21 p r) (ec41470_6894_1g1_113 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_105 ec41470_6894_1g1_117) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_255 p r (ec41470_6894_1g1_21 p r) (ec41470_6894_1g1_113 p) ec41470_6894_1g1_105 ec41470_6894_1g1_117 (ec41470_6894_1g1_334 p r)

private theorem ec41470_6894_1g1_342 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_6894_1g1_74 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec41470_6894_1g1_16 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_125 ec41470_6894_1g1_162) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_321 p r (ec41470_6894_1g1_246 p r ec41470_6894_1g1_88 (ec41470_6894_1g1_74 p) (ec41470_6894_1g1_243 p r) (ec41470_6894_1g1_248 p r))

private theorem ec41470_6894_1g1_343 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_125 ec41470_6894_1g1_162) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_342 p r (ec41470_6894_1g1_53 p).2.1

private theorem ec41470_6894_1g1_344 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r) ec41470_6894_1g1_6 ec41470_6894_1g1_49 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_249 p r ec41470_6894_1g1_6 (ec41470_6894_1g1_137 p r) ec41470_6894_1g1_49 (ec41470_6894_1g1_338 p r)

private theorem ec41470_6894_1g1_345 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r)) (ec41470_6894_1g1_137 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_6894_1g1_90 ec41470_6894_1g1_6) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_246 p r ec41470_6894_1g1_6 (ec41470_6894_1g1_137 p r) ec41470_6894_1g1_49 (ec41470_6894_1g1_338 p r)

private theorem ec41470_6894_1g1_346 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_6894_1g1_137 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_6894_1g1_90 ec41470_6894_1g1_6) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_247 p r ec41470_6894_1g1_6 (ec41470_6894_1g1_137 p r) ec41470_6894_1g1_49 (ec41470_6894_1g1_338 p r)

private theorem ec41470_6894_1g1_347 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) (ec41470_6894_1g1_21 p r) ec41470_6894_1g1_104 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_6894_1g1_114 p) (ec41470_6894_1g1_21 p r)) (Nat.add ec41470_6894_1g1_101 ec41470_6894_1g1_104) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_257 p r (ec41470_6894_1g1_114 p) (ec41470_6894_1g1_21 p r) ec41470_6894_1g1_101 ec41470_6894_1g1_104 (ec41470_6894_1g1_339 p r)

private theorem ec41470_6894_1g1_348 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_6894_1g1_79 p) ec41470_6894_1g1_10) ec41470_6894_1g1_174 → @Eq Real (ec41470_6894_1g1_114 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_6894_1g1_79 p) ec41470_6894_1g1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_102 ec41470_6894_1g1_174) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_254 p r (ec41470_6894_1g1_114 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_6894_1g1_79 p) ec41470_6894_1g1_10) ec41470_6894_1g1_102 ec41470_6894_1g1_174 (ec41470_6894_1g1_340 p r)

private theorem ec41470_6894_1g1_349 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.mul (Nat.succ (nat_lit 6399)) ec41470_6894_1g1_193) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_256 p r ec41470_6894_1g1_193 Bool.false (nat_lit 6399) (ec41470_6894_1g1_343 p r)

private theorem ec41470_6894_1g1_350 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_6894_1g1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_6894_1g1_7) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_155 ec41470_6894_1g1_139) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_277 p r (ec41470_6894_1g1_293 p r)

private theorem ec41470_6894_1g1_351 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_155 ec41470_6894_1g1_139) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_350 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel)))

private theorem ec41470_6894_1g1_352 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_6894_1g1_25) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_6894_1g1_90 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_247 p r (nat_lit 1) ec41470_6894_1g1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17466108)) (ec41470_6894_1g1_344 p r)

private theorem ec41470_6894_1g1_353 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r)) ec41470_6894_1g1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_6894_1g1_90 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_246 p r (nat_lit 1) ec41470_6894_1g1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17466108)) (ec41470_6894_1g1_344 p r)

private theorem ec41470_6894_1g1_354 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_6894_1g1_78 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 214) (ec41470_6894_1g1_37 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_140 ec41470_6894_1g1_148) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_291 p r (ec41470_6894_1g1_278 p r)

private theorem ec41470_6894_1g1_355 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_140 ec41470_6894_1g1_148) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_354 p r (ec41470_6894_1g1_60 p).2.1

private theorem ec41470_6894_1g1_356 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_6894_1g1_114 p) (ec41470_6894_1g1_21 p r)) ec41470_6894_1g1_168 → @Eq Real (ec41470_6894_1g1_137 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_6894_1g1_114 p) (ec41470_6894_1g1_21 p r)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_98 ec41470_6894_1g1_168) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_254 p r (ec41470_6894_1g1_137 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_6894_1g1_114 p) (ec41470_6894_1g1_21 p r)) ec41470_6894_1g1_98 ec41470_6894_1g1_168 (ec41470_6894_1g1_346 p r)

private theorem ec41470_6894_1g1_357 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_6894_1g1_78 p) ec41470_6894_1g1_12) (Nat.add ec41470_6894_1g1_141 ec41470_6894_1g1_143) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_290 p r (ec41470_6894_1g1_281 p r)

private theorem ec41470_6894_1g1_358 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.mul (Nat.succ (nat_lit 19199)) ec41470_6894_1g1_192) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_256 p r ec41470_6894_1g1_192 Bool.false (nat_lit 19199) (ec41470_6894_1g1_351 p r)

private theorem ec41470_6894_1g1_359 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec41470_6894_1g1_25)) (Nat.mul (nat_lit 69) ec41470_6894_1g1_94) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_252 p r ec41470_6894_1g1_25 ec41470_6894_1g1_94 (nat_lit 69) (ec41470_6894_1g1_352 p r)

private theorem ec41470_6894_1g1_360 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.mul (Nat.succ (nat_lit 6399)) ec41470_6894_1g1_190) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_256 p r ec41470_6894_1g1_190 Bool.false (nat_lit 6399) (ec41470_6894_1g1_355 p r)

private theorem ec41470_6894_1g1_361 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_6894_1g1_75 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec41470_6894_1g1_16 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_126 ec41470_6894_1g1_156) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_320 p r (ec41470_6894_1g1_246 p r ec41470_6894_1g1_85 (ec41470_6894_1g1_75 p) (ec41470_6894_1g1_239 p r) (ec41470_6894_1g1_270 p r))

private theorem ec41470_6894_1g1_362 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_126 ec41470_6894_1g1_156) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_361 p r (ec41470_6894_1g1_54 p).2.1

private theorem ec41470_6894_1g1_363 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_6894_1g1_25 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add (nat_lit 0) ec41470_6894_1g1_93) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_258 p r OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_6894_1g1_25 (nat_lit 0) ec41470_6894_1g1_93 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_6894_1g1_250 p r)) (ec41470_6894_1g1_353 p r)

private theorem ec41470_6894_1g1_364 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add (nat_lit 0) ec41470_6894_1g1_93) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_363 p r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

private theorem ec41470_6894_1g1_365 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec41470_6894_1g1_71) ec41470_6894_1g1_115 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec41470_6894_1g1_25) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec41470_6894_1g1_71) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_96 ec41470_6894_1g1_115) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_258 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec41470_6894_1g1_25) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec41470_6894_1g1_71) ec41470_6894_1g1_96 ec41470_6894_1g1_115 (ec41470_6894_1g1_359 p r)

private theorem ec41470_6894_1g1_366 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) ec41470_6894_1g1_202 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_195 ec41470_6894_1g1_202) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_260 p r ec41470_6894_1g1_195 ec41470_6894_1g1_202 Bool.false Bool.false (ec41470_6894_1g1_358 p r)

private theorem ec41470_6894_1g1_367 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_6894_1g1_28 ec41470_6894_1g1_9)) (Nat.add ec41470_6894_1g1_144 ec41470_6894_1g1_138) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_289 p r (ec41470_6894_1g1_292 p r)

private theorem ec41470_6894_1g1_368 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.mul (Nat.succ (nat_lit 426626)) ec41470_6894_1g1_99) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_256 p r ec41470_6894_1g1_99 Bool.true (nat_lit 426626) (ec41470_6894_1g1_364 p r)

private theorem ec41470_6894_1g1_369 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.mul (Nat.succ (nat_lit 6399)) ec41470_6894_1g1_185) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_256 p r ec41470_6894_1g1_185 Bool.false (nat_lit 6399) (ec41470_6894_1g1_362 p r)

private theorem ec41470_6894_1g1_370 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) ec41470_6894_1g1_8 ec41470_6894_1g1_128 → @Eq Real ec41470_6894_1g1_8 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_6894_1g1_28 ec41470_6894_1g1_9) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_187 ec41470_6894_1g1_128) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_259 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_6894_1g1_28 ec41470_6894_1g1_9) ec41470_6894_1g1_8 ec41470_6894_1g1_187 ec41470_6894_1g1_128 (ec41470_6894_1g1_367 p r)

private theorem ec41470_6894_1g1_371 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_6894_1g1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec41470_6894_1g1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_131 ec41470_6894_1g1_145) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_299 p r (ec41470_6894_1g1_285 p r)

private theorem ec41470_6894_1g1_372 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_131 ec41470_6894_1g1_145) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_371 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 4) (nat_lit 2) (nat_lit 2) ((by decide +kernel)))

private theorem ec41470_6894_1g1_373 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) ec41470_6894_1g1_197 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_189 ec41470_6894_1g1_197) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_260 p r ec41470_6894_1g1_189 ec41470_6894_1g1_197 Bool.false Bool.false (ec41470_6894_1g1_369 p r)

private theorem ec41470_6894_1g1_374 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.mul (Nat.succ (nat_lit 6399)) ec41470_6894_1g1_183) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_256 p r ec41470_6894_1g1_183 Bool.false (nat_lit 6399) (ec41470_6894_1g1_372 p r)

private theorem ec41470_6894_1g1_375 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_6894_1g1_79 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec41470_6894_1g1_37 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_123 ec41470_6894_1g1_149) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_311 p r (ec41470_6894_1g1_279 p r)

private theorem ec41470_6894_1g1_376 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_123 ec41470_6894_1g1_149) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_375 p r (ec41470_6894_1g1_59 p).2.1

private theorem ec41470_6894_1g1_377 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_6894_1g1_16 p) (ec41470_6894_1g1_37 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_147 ec41470_6894_1g1_120) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_280 p r (ec41470_6894_1g1_314 p r)

private theorem ec41470_6894_1g1_378 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_147 ec41470_6894_1g1_120) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_377 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec41470_6894_1g1_2 p) (ec41470_6894_1g1_19 p) (ec41470_6894_1g1_27 p))

private theorem ec41470_6894_1g1_379 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.mul (Nat.succ (nat_lit 6399)) ec41470_6894_1g1_181) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_256 p r ec41470_6894_1g1_181 Bool.false (nat_lit 6399) (ec41470_6894_1g1_376 p r)

private theorem ec41470_6894_1g1_380 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) ec41470_6894_1g1_176 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_188 ec41470_6894_1g1_176) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_260 p r ec41470_6894_1g1_188 ec41470_6894_1g1_176 Bool.false Bool.false (ec41470_6894_1g1_374 p r)

private theorem ec41470_6894_1g1_381 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.mul (Nat.succ (nat_lit 1407999)) ec41470_6894_1g1_178) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_256 p r ec41470_6894_1g1_178 Bool.false (nat_lit 1407999) (ec41470_6894_1g1_378 p r)

private theorem ec41470_6894_1g1_382 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) ec41470_6894_1g1_217 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_184 ec41470_6894_1g1_217) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_260 p r ec41470_6894_1g1_184 ec41470_6894_1g1_217 Bool.false Bool.false (ec41470_6894_1g1_379 p r)

private theorem ec41470_6894_1g1_383 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) ec41470_6894_1g1_196 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_180 ec41470_6894_1g1_196) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_260 p r ec41470_6894_1g1_180 ec41470_6894_1g1_196 Bool.false Bool.false (ec41470_6894_1g1_381 p r)

private theorem ec41470_6894_1g1_384 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (ec41470_6894_1g1_110 p) (ec41470_6894_1g1_137 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_153 ec41470_6894_1g1_97) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_258 p r (ec41470_6894_1g1_110 p) (ec41470_6894_1g1_137 p r) ec41470_6894_1g1_153 ec41470_6894_1g1_97 (ec41470_6894_1g1_247 p r ec41470_6894_1g1_84 (ec41470_6894_1g1_110 p) (ec41470_6894_1g1_237 p r) (ec41470_6894_1g1_271 p r)) (ec41470_6894_1g1_345 p r)

private theorem ec41470_6894_1g1_385 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec41470_6894_1g1_71) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_6894_1g1_7) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_118 ec41470_6894_1g1_152) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_337 p r (ec41470_6894_1g1_251 p r ec41470_6894_1g1_7 ec41470_6894_1g1_150 (nat_lit 256) (ec41470_6894_1g1_246 p r ec41470_6894_1g1_83 ec41470_6894_1g1_7 (ec41470_6894_1g1_235 p r) (ec41470_6894_1g1_272 p r)))

private theorem ec41470_6894_1g1_386 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_118 ec41470_6894_1g1_152) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_385 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec41470_6894_1g1_387 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_6894_1g1_12 ec41470_6894_1g1_71 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_112 ec41470_6894_1g1_143) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_331 p r (ec41470_6894_1g1_281 p r)

private theorem ec41470_6894_1g1_388 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_112 ec41470_6894_1g1_143) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_387 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec41470_6894_1g1_389 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.mul (Nat.succ (nat_lit 749)) ec41470_6894_1g1_179) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_256 p r ec41470_6894_1g1_179 Bool.false (nat_lit 749) (ec41470_6894_1g1_386 p r)

private theorem ec41470_6894_1g1_390 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_6894_1g1_79 p) ec41470_6894_1g1_10) (Nat.add ec41470_6894_1g1_124 ec41470_6894_1g1_136) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_310 p r (ec41470_6894_1g1_297 p r)

private theorem ec41470_6894_1g1_391 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.mul (Nat.succ (nat_lit 172799)) ec41470_6894_1g1_175) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_256 p r ec41470_6894_1g1_175 Bool.false (nat_lit 172799) (ec41470_6894_1g1_388 p r)

private theorem ec41470_6894_1g1_392 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) ec41470_6894_1g1_198 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_182 ec41470_6894_1g1_198) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_260 p r ec41470_6894_1g1_182 ec41470_6894_1g1_198 Bool.false Bool.false (ec41470_6894_1g1_389 p r)

private theorem ec41470_6894_1g1_393 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (ec41470_6894_1g1_21 p r) (ec41470_6894_1g1_113 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_105 ec41470_6894_1g1_117) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_341 p r (ec41470_6894_1g1_318 p r)

private theorem ec41470_6894_1g1_394 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_6894_1g1_8 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_6894_1g1_28 ec41470_6894_1g1_9) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_187 ec41470_6894_1g1_128) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_370 p r (ec41470_6894_1g1_300 p r)

private theorem ec41470_6894_1g1_395 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_187 ec41470_6894_1g1_128) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_394 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec41470_6894_1g1_396 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_195 ec41470_6894_1g1_202) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_366 p r (ec41470_6894_1g1_309 p r)

private theorem ec41470_6894_1g1_397 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_6894_1g1_250 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_6894_1g1_114 p) (ec41470_6894_1g1_21 p r)) (Nat.add ec41470_6894_1g1_101 ec41470_6894_1g1_104) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_347 p r (ec41470_6894_1g1_333 p r)

private theorem ec41470_6894_1g1_398 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.mul (Nat.succ (nat_lit 19199)) ec41470_6894_1g1_212) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_256 p r ec41470_6894_1g1_212 Bool.false (nat_lit 19199) (ec41470_6894_1g1_395 p r)

private theorem ec41470_6894_1g1_399 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_6894_1g1_113 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_6894_1g1_78 p) ec41470_6894_1g1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_116 ec41470_6894_1g1_186) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_325 p r (ec41470_6894_1g1_357 p r)

private theorem ec41470_6894_1g1_400 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) ec41470_6894_1g1_223 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_213 ec41470_6894_1g1_223) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_260 p r ec41470_6894_1g1_213 ec41470_6894_1g1_223 Bool.false Bool.false (ec41470_6894_1g1_398 p r)

private theorem ec41470_6894_1g1_401 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_116 ec41470_6894_1g1_186) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_399 p r ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_6894_1g1_109 p) (ec41470_6894_1g1_76 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec41470_6894_1g1_63 (ec41470_6894_1g1_76 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 2))) ((by decide +kernel))).1 ((ec41470_6894_1g1_60 p).1 (ec41470_6894_1g1_266 p)))

private theorem ec41470_6894_1g1_402 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec41470_6894_1g1_25) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec41470_6894_1g1_71) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_96 ec41470_6894_1g1_115) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_365 p r (ec41470_6894_1g1_330 p r)

private theorem ec41470_6894_1g1_403 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_96 ec41470_6894_1g1_115) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_402 p r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1

private theorem ec41470_6894_1g1_404 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.mul (Nat.succ (nat_lit 6399)) ec41470_6894_1g1_210) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_256 p r ec41470_6894_1g1_210 Bool.false (nat_lit 6399) (ec41470_6894_1g1_401 p r)

private theorem ec41470_6894_1g1_405 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.mul (Nat.succ (nat_lit 6182)) ec41470_6894_1g1_169) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_256 p r ec41470_6894_1g1_169 Bool.true (nat_lit 6182) (ec41470_6894_1g1_403 p r)

private theorem ec41470_6894_1g1_406 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) ec41470_6894_1g1_227 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_211 ec41470_6894_1g1_227) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_260 p r ec41470_6894_1g1_211 ec41470_6894_1g1_227 Bool.false Bool.true (ec41470_6894_1g1_404 p r)

private theorem ec41470_6894_1g1_407 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) ec41470_6894_1g1_219 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_170 ec41470_6894_1g1_219) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_260 p r ec41470_6894_1g1_170 ec41470_6894_1g1_219 Bool.true Bool.false (ec41470_6894_1g1_405 p r)

private theorem ec41470_6894_1g1_408 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_189 ec41470_6894_1g1_197) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_373 p r (ec41470_6894_1g1_349 p r)

private theorem ec41470_6894_1g1_409 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) ec41470_6894_1g1_231 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_222 ec41470_6894_1g1_231) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_260 p r ec41470_6894_1g1_222 ec41470_6894_1g1_231 Bool.false Bool.false (ec41470_6894_1g1_408 p r)

private theorem ec41470_6894_1g1_410 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_182 ec41470_6894_1g1_198) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_392 p r (ec41470_6894_1g1_336 p r)

private theorem ec41470_6894_1g1_411 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_180 ec41470_6894_1g1_196) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_383 p r (ec41470_6894_1g1_360 p r)

private theorem ec41470_6894_1g1_412 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_6894_1g1_114 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_6894_1g1_79 p) ec41470_6894_1g1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_102 ec41470_6894_1g1_174) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_348 p r (ec41470_6894_1g1_390 p r)

private theorem ec41470_6894_1g1_413 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) ec41470_6894_1g1_234 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_221 ec41470_6894_1g1_234) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_260 p r ec41470_6894_1g1_221 ec41470_6894_1g1_234 Bool.false Bool.false (ec41470_6894_1g1_410 p r)

private theorem ec41470_6894_1g1_414 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_102 ec41470_6894_1g1_174) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_412 p r ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_6894_1g1_108 p) (ec41470_6894_1g1_73 p) Bool.false (nat_lit 4) (nat_lit 1) (ec41470_6894_1g1_106 p) ((by decide +kernel))).1 ((ec41470_6894_1g1_59 p).1 (ec41470_6894_1g1_266 p)))

private theorem ec41470_6894_1g1_415 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.mul (Nat.succ (nat_lit 6399)) ec41470_6894_1g1_206) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_256 p r ec41470_6894_1g1_206 Bool.false (nat_lit 6399) (ec41470_6894_1g1_414 p r)

private theorem ec41470_6894_1g1_416 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_188 ec41470_6894_1g1_176) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_380 p r (ec41470_6894_1g1_391 p r)

private theorem ec41470_6894_1g1_417 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_6894_1g1_137 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_6894_1g1_114 p) (ec41470_6894_1g1_21 p r)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_98 ec41470_6894_1g1_168) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_356 p r (ec41470_6894_1g1_397 p r)

private theorem ec41470_6894_1g1_418 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_213 ec41470_6894_1g1_223) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_400 p r (ec41470_6894_1g1_396 p r)

private theorem ec41470_6894_1g1_419 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_184 ec41470_6894_1g1_217) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_382 p r (ec41470_6894_1g1_416 p r)

private theorem ec41470_6894_1g1_420 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_170 ec41470_6894_1g1_219) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_407 p r (ec41470_6894_1g1_411 p r)

private theorem ec41470_6894_1g1_421 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_221 ec41470_6894_1g1_234) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_413 p r (ec41470_6894_1g1_418 p r)

private theorem ec41470_6894_1g1_422 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_222 ec41470_6894_1g1_231) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_409 p r (ec41470_6894_1g1_419 p r)

private theorem ec41470_6894_1g1_423 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) ec41470_6894_1g1_245 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add ec41470_6894_1g1_242 ec41470_6894_1g1_245) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_260 p r ec41470_6894_1g1_242 ec41470_6894_1g1_245 Bool.false Bool.true (ec41470_6894_1g1_421 p r)

private theorem ec41470_6894_1g1_426 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_260 p r

private theorem ec41470_6894_1g1_427 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_6894_1g1_250 p r) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_256 p r

private theorem ec41470_6894_1g1_428 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_6894_1g1_108 p) → @LE.le Real Real.instLE (ec41470_6894_1g1_5 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_6894_1g1_108 p) (ec41470_6894_1g1_5 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_6894_1g1_108 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_6894_1g1_5 p r) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_6894_1g1_108 p) (ec41470_6894_1g1_5 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_6894_1g1_108 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_6894_1g1_5 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_6894_1g1_108 p) (ec41470_6894_1g1_5 p r))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_6894_1g1_108 p) → @LE.le Real Real.instLE (ec41470_6894_1g1_108 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_6894_1g1_108 p) (ec41470_6894_1g1_5 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_6894_1g1_5 p r) → @LE.le Real Real.instLE (ec41470_6894_1g1_5 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_6894_1g1_108 p) (ec41470_6894_1g1_5 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_6894_1g1_108 p) (ec41470_6894_1g1_5 p r)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_6894_1g1_108 p) (ec41470_6894_1g1_5 p r))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_6894_1g1_108 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_6894_1g1_5 p r)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_6894_1g1_108 p) (ec41470_6894_1g1_5 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_6894_1g1_108 p) (ec41470_6894_1g1_5 p r))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_6894_1g1_108 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_6894_1g1_5 p r))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_6894_1g1_127 p r

private theorem ec41470_6894_1g1_429 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec41470_6894_1g1_130 p r) (ec41470_6894_1g1_107 p)) → @LT.lt Real Real.instLT (ec41470_6894_1g1_107 p) (ec41470_6894_1g1_425 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec41470_6894_1g1_130 p r) (ec41470_6894_1g1_107 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec41470_6894_1g1_425 p r) (ec41470_6894_1g1_107 p) h

private theorem ec41470_6894_1g1_430 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec41470_6894_1g1_130 p r) (ec41470_6894_1g1_107 p)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_6894_1g1_425 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec41470_6894_1g1_130 p r) (ec41470_6894_1g1_107 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_6894_1g1_107 p) (ec41470_6894_1g1_425 p r) ((ec41470_6894_1g1_100 p).1 (ec41470_6894_1g1_11 p ec41470_6894_1g1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 10))).1 (ec41470_6894_1g1_11 p ec41470_6894_1g1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 100))).1) (ec41470_6894_1g1_429 p r h)

private theorem ec41470_6894_1g1_431_q842_oai :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec41470_6894_1g1_130 p r) (ec41470_6894_1g1_107 p)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec41470_6894_1g1_130 p r) (ec41470_6894_1g1_107 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 17466108) ec41470_6894_1g1_90 (ec41470_6894_1g1_244 p r) (Nat.add ec41470_6894_1g1_263 ec41470_6894_1g1_264) (ec41470_6894_1g1_426 p r ec41470_6894_1g1_263 ec41470_6894_1g1_264 Bool.true Bool.true (ec41470_6894_1g1_426 p r ec41470_6894_1g1_236 ec41470_6894_1g1_240 Bool.true Bool.false (ec41470_6894_1g1_426 p r ec41470_6894_1g1_204 ec41470_6894_1g1_229 Bool.true Bool.true (ec41470_6894_1g1_426 p r ec41470_6894_1g1_172 ec41470_6894_1g1_103 Bool.false Bool.true (ec41470_6894_1g1_427 p r ec41470_6894_1g1_171 Bool.false (nat_lit 6399) (ec41470_6894_1g1_393 p r (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec41470_6894_1g1_424 p r) (ec41470_6894_1g1_109 p) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.bounds p r).2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec41470_6894_1g1_424 p r) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec41470_6894_1g1_424 p r) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec41470_6894_1g1_425 p r) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec41470_6894_1g1_428 p r).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 20) ec41470_6894_1g1_18 (ec41470_6894_1g1_163 p) (Nat.add ec41470_6894_1g1_55 ec41470_6894_1g1_67) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_6894_1g1_108 p) (nat_lit 0) (ec41470_6894_1g1_26 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec41470_6894_1g1_167 p)) (ec41470_6894_1g1_165 p (nat_lit 1) (ec41470_6894_1g1_108 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec41470_6894_1g1_218 p)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_6894_1g1_167 p) ec41470_6894_1g1_55 ec41470_6894_1g1_67 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_6894_1g1_167 p) ec41470_6894_1g1_47 Bool.false (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_6894_1g1_167 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_6894_1g1_73 p) (nat_lit 0) ec41470_6894_1g1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_6894_1g1_167 p)) (ec41470_6894_1g1_164 p ec41470_6894_1g1_1 (ec41470_6894_1g1_73 p) (ec41470_6894_1g1_121 p) (ec41470_6894_1g1_166 p)) ((ec41470_6894_1g1_57 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (OAI.NumberTheory.ABC.Effective.Params.s p)).1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_6894_1g1_167 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec41470_6894_1g1_73 p)) (ec41470_6894_1g1_108 p) ec41470_6894_1g1_48 ec41470_6894_1g1_33 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_6894_1g1_167 p) (ec41470_6894_1g1_73 p) ec41470_6894_1g1_40 (nat_lit 4) (ec41470_6894_1g1_165 p ec41470_6894_1g1_1 (ec41470_6894_1g1_73 p) (ec41470_6894_1g1_121 p) (ec41470_6894_1g1_166 p))) (ec41470_6894_1g1_164 p (nat_lit 1) (ec41470_6894_1g1_108 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec41470_6894_1g1_218 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec41470_6894_1g1_108 p) (ec41470_6894_1g1_73 p) Bool.false (nat_lit 4) (nat_lit 0) (ec41470_6894_1g1_106 p)))))) (ec41470_6894_1g1_430 p r h)))))) (ec41470_6894_1g1_368 p r)) (ec41470_6894_1g1_420 p r)) (ec41470_6894_1g1_422 p r)) (ec41470_6894_1g1_423 p r (ec41470_6894_1g1_426 p r ec41470_6894_1g1_225 ec41470_6894_1g1_238 Bool.false Bool.true (ec41470_6894_1g1_426 p r ec41470_6894_1g1_200 ec41470_6894_1g1_207 Bool.false Bool.false (ec41470_6894_1g1_427 p r ec41470_6894_1g1_199 Bool.false (nat_lit 6399) (ec41470_6894_1g1_417 p r ((ec41470_6894_1g1_428 p r).2.2.2.2.2.1 (ec41470_6894_1g1_430 p r h)))) (ec41470_6894_1g1_415 p r)) (ec41470_6894_1g1_406 p r (ec41470_6894_1g1_426 p r ec41470_6894_1g1_177 ec41470_6894_1g1_215 Bool.true Bool.false (ec41470_6894_1g1_427 p r ec41470_6894_1g1_173 Bool.true (nat_lit 6399) (ec41470_6894_1g1_384 p r (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec41470_6894_1g1_107 p) (ec41470_6894_1g1_425 p r) (ec41470_6894_1g1_429 p r h) (ec41470_6894_1g1_269 p)))) (ec41470_6894_1g1_335 p r)))))) ((by decide +kernel))

end

end Plan
end OAI.NumberTheory.ABC.Effective.Fold
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_6894_1g1_431_q842_oai := @OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_6894_1g1_431_q842_oai
