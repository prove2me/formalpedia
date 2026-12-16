-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Fold.Plan.paths_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:53:23.954948+00:00
-- url     : https://prove2.me/submissions/76014d3c-b736-4d46-a44a-d248e889d1d6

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
import Definitions.hex_54.hex_29.Def_OAIQ842AE017
import Theorems.hex_93.hex_14.Thm_OAI_NumberTheory_ABC_Effective_Fold_Plan_ec41470_4617_1_777_q842
import Theorems.hex_d1.hex_67.Thm_OAI_NumberTheory_ABC_Effective_Fold_Plan_ec41470_5001_1_1145_q842
import Theorems.hex_50.hex_45.Thm_OAI_NumberTheory_ABC_Effective_Params_bounds_q842
import Theorems.hex_1d.hex_35.Thm_OAI_NumberTheory_ABC_Transport_Routing_Shuttle_enlarge_q842
import Theorems.hex_e8.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe_q842
import Theorems.hex_fa.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_q842
import Theorems.hex_d0.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_q842
import Theorems.hex_86.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_q842
import Theorems.hex_b7.hex_74.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_q842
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
import Theorems.hex_d1.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_q842
import Theorems.hex_e4.hex_e6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_q842
import Theorems.hex_2c.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_q842
import Theorems.hex_b0.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_q842
import Theorems.hex_b7.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_q842
import Theorems.hex_0c.hex_62.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_q842
import Theorems.hex_54.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_q842
import Theorems.hex_7d.hex_b7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_q842
import Theorems.hex_77.hex_17.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS_q842
import Theorems.hex_26.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_q842
import Theorems.hex_b2.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_q842

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_NetworkConstruction
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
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

private theorem ec41470_4531_1_9 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (@Eq Real (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 512) (@instOfNatAtLeastTwo Real (nat_lit 512) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 511) (instOfNatNat (nat_lit 511))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 510) (instOfNatNat (nat_lit 510))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 196) (instOfNatNat (nat_lit 196)))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r)) (And (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214)))))) (And (@LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r)) (And (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.ABC.Effective.Fold.Plan.bounds p r

private theorem ec41470_4531_1_18 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 512) (@instOfNatAtLeastTwo Real (nat_lit 512) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 511) (instOfNatNat (nat_lit 511))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 510) (instOfNatNat (nat_lit 510))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 196) (instOfNatNat (nat_lit 196))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (ec41470_4531_1_9 p r).1

private theorem ec41470_4531_1_19 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2.1

private theorem ec41470_4531_1_53 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_4531_1_33 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4531_1_33 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_4531_1_33 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4531_1_33 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4531_1_33 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_4531_1_33 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_4531_1_33 p) → @LE.le Real Real.instLE (ec41470_4531_1_33 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4531_1_33 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec41470_4531_1_33 p)

private theorem ec41470_4531_1_65 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 512) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 512) (nat_lit 9) (nat_lit 2) ((by decide +kernel))

private theorem ec41470_4531_1_66 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel))

private theorem ec41470_4531_1_86 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel))

private theorem ec41470_4531_1_89 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec41470_4531_1_90 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_4531_1_36)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_4531_1_36)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_4531_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_4531_1_36) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_4531_1_36 ((by decide +kernel))).2

private theorem ec41470_4531_1_97 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_4531_1_33 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4531_1_33 p) ec41470_4531_1_40)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4531_1_33 p) ec41470_4531_1_40)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_4531_1_40 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_4531_1_33 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_4531_1_33 p) → @LE.le Real Real.instLE (ec41470_4531_1_33 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4531_1_33 p) ec41470_4531_1_40) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_4531_1_53 p ec41470_4531_1_40 ((by decide +kernel))).2

private theorem ec41470_4531_1_98 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_4531_1_33 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4531_1_33 p) ec41470_4531_1_37)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4531_1_33 p) ec41470_4531_1_37)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_4531_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_4531_1_33 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_4531_1_33 p) → @LE.le Real Real.instLE (ec41470_4531_1_33 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4531_1_33 p) ec41470_4531_1_37) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_4531_1_53 p ec41470_4531_1_37 ((by decide +kernel))).2

private theorem ec41470_4531_1_99 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_4531_1_33 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4531_1_33 p) ec41470_4531_1_28)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4531_1_33 p) ec41470_4531_1_28)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_4531_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_4531_1_33 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_4531_1_33 p) → @LE.le Real Real.instLE (ec41470_4531_1_33 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4531_1_33 p) ec41470_4531_1_28) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_4531_1_53 p ec41470_4531_1_28 ((by decide +kernel))).2

private theorem ec41470_4531_1_100 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4531_1_33 p) ec41470_4531_1_28)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_4531_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_4531_1_33 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_4531_1_99 p).2.1

private theorem ec41470_4531_1_131 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_4531_1_123 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_4531_1_123 p))) (ec41470_4531_1_123 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec41470_4531_1_123 p)

private theorem ec41470_4531_1_132 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_4531_1_119 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_4531_1_119 p))) (ec41470_4531_1_119 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec41470_4531_1_119 p)

private theorem ec41470_4531_1_134 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_4531_1_123 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_4531_1_131 p).1

private theorem ec41470_4531_1_154 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec41470_4531_1_105 ec41470_4531_1_30) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec41470_4531_1_30) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec41470_4531_1_30) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec41470_4531_1_105 ec41470_4531_1_30 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec41470_4531_1_231 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec41470_4531_1_108 (ec41470_4531_1_120 p)) (ec41470_4531_1_120 p) Bool.false (nat_lit 512) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec41470_4531_1_108 (ec41470_4531_1_120 p) Bool.false (nat_lit 512) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 512))

private theorem ec41470_4531_1_271 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_4531_1_1 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_4531_1_238 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec41470_4531_1_1 p r) (ec41470_4531_1_238 p) (ec41470_4531_1_18 p r)

private theorem ec41470_4531_1_274 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_4531_1_35 ec41470_4531_1_259 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_4531_1_35 ec41470_4531_1_259) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4531_1_35 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec41470_4531_1_35 ec41470_4531_1_259

private theorem ec41470_4531_1_276 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_4531_1_35 ec41470_4531_1_259 ec41470_4531_1_35 ec41470_4531_1_259 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec41470_4531_1_35 ec41470_4531_1_259

private theorem ec41470_4531_1_279 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_4531_1_35 ec41470_4531_1_259 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_4531_1_35 ec41470_4531_1_259) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4531_1_35 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec41470_4531_1_35 ec41470_4531_1_259

private theorem ec41470_4531_1_302 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_4531_1_186) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec41470_4531_1_186 Bool.false (nat_lit 10000000000) (nat_lit 1) ec41470_4531_1_154

private theorem ec41470_4531_1_346 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2052) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2052) ec41470_4531_1_32 (ec41470_4531_1_323 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2052) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2052) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2052) ec41470_4531_1_32 (ec41470_4531_1_323 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4531_1_32 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 2052) ec41470_4531_1_32 (ec41470_4531_1_323 p)

private theorem ec41470_4531_1_348 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2052) ec41470_4531_1_32 (ec41470_4531_1_323 p) ec41470_4531_1_32 (ec41470_4531_1_323 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 2052) ec41470_4531_1_32 (ec41470_4531_1_323 p)

private theorem ec41470_4531_1_349 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2052) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2052) ec41470_4531_1_32 (ec41470_4531_1_323 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2052) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2052) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2052) ec41470_4531_1_32 (ec41470_4531_1_323 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4531_1_32 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 2052) ec41470_4531_1_32 (ec41470_4531_1_323 p)

private theorem ec41470_4531_1_430 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_4531_1_35 ec41470_4531_1_259 ec41470_4531_1_2 ec41470_4531_1_77 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec41470_4531_1_35 ec41470_4531_1_259 ec41470_4531_1_2 ec41470_4531_1_186 ec41470_4531_1_77 ec41470_4531_1_276

private theorem ec41470_4531_1_456 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2052) ec41470_4531_1_32 (ec41470_4531_1_323 p) ec41470_4531_1_0 (ec41470_4531_1_148 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 2052) ec41470_4531_1_32 (ec41470_4531_1_323 p) ec41470_4531_1_0 (ec41470_4531_1_238 p) (ec41470_4531_1_148 p) (ec41470_4531_1_348 p)

private theorem ec41470_4531_1_480 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6747228) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6747228) ec41470_4531_1_147 (ec41470_4531_1_476 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6747228) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6747228) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6747228) ec41470_4531_1_147 (ec41470_4531_1_476 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4531_1_147 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 6747228) ec41470_4531_1_147 (ec41470_4531_1_476 p r)

private theorem ec41470_4531_1_482 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72326844) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72326844) ec41470_4531_1_146 (ec41470_4531_1_477 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72326844) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72326844) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72326844) ec41470_4531_1_146 (ec41470_4531_1_477 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4531_1_146 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 72326844) ec41470_4531_1_146 (ec41470_4531_1_477 p r)

private theorem ec41470_4531_1_483 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6747228) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6747228) ec41470_4531_1_147 (ec41470_4531_1_476 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6747228) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6747228) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6747228) ec41470_4531_1_147 (ec41470_4531_1_476 p r) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 6747228) ec41470_4531_1_147 (ec41470_4531_1_476 p r)

private theorem ec41470_4531_1_484 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72326844) ec41470_4531_1_146 (ec41470_4531_1_477 p r) ec41470_4531_1_146 (ec41470_4531_1_477 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 72326844) ec41470_4531_1_146 (ec41470_4531_1_477 p r)

private theorem ec41470_4531_1_485 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6747228) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6747228) ec41470_4531_1_147 (ec41470_4531_1_476 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6747228) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6747228) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6747228) ec41470_4531_1_147 (ec41470_4531_1_476 p r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4531_1_147 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 6747228) ec41470_4531_1_147 (ec41470_4531_1_476 p r)

private theorem ec41470_4531_1_487 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72326844) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72326844) ec41470_4531_1_146 (ec41470_4531_1_477 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72326844) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72326844) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72326844) ec41470_4531_1_146 (ec41470_4531_1_477 p r) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 72326844) ec41470_4531_1_146 (ec41470_4531_1_477 p r)

private theorem ec41470_4531_1_488 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6747228) ec41470_4531_1_147 (ec41470_4531_1_476 p r) ec41470_4531_1_147 (ec41470_4531_1_476 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 6747228) ec41470_4531_1_147 (ec41470_4531_1_476 p r)

private theorem ec41470_4531_1_489 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72326844) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72326844) ec41470_4531_1_146 (ec41470_4531_1_477 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72326844) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72326844) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72326844) ec41470_4531_1_146 (ec41470_4531_1_477 p r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4531_1_146 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 72326844) ec41470_4531_1_146 (ec41470_4531_1_477 p r)

private theorem ec41470_4531_1_490 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_481 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_481 p r) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_4531_1_481 p r)

private theorem ec41470_4531_1_491 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_4531_1_481 p r)

private theorem ec41470_4531_1_492 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_486 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_486 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_486 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec41470_4531_1_486 p r)

private theorem ec41470_4531_1_493 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_481 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_481 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_4531_1_481 p r)

private theorem ec41470_4531_1_494 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_4531_1_481 p r)

private theorem ec41470_4531_1_495 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_481 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_481 p r) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_4531_1_481 p r)

private theorem ec41470_4531_1_496 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_486 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_486 p r) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_4531_1_486 p r)

private theorem ec41470_4531_1_497 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_486 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_486 p r) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_4531_1_486 p r)

private theorem ec41470_4531_1_498 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_4531_1_486 p r)

private theorem ec41470_4531_1_499 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_481 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_481 p r) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_4531_1_481 p r)

private theorem ec41470_4531_1_500 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_486 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_486 p r) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_4531_1_486 p r)

private theorem ec41470_4531_1_501 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_4531_1_486 p r)

private theorem ec41470_4531_1_502 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_486 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_486 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_4531_1_486 p r)

private theorem ec41470_4531_1_503 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_486 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_486 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_4531_1_486 p r)

private theorem ec41470_4531_1_504 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_481 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_481 p r) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec41470_4531_1_481 p r)

private theorem ec41470_4531_1_505 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_481 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_481 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_4531_1_481 p r)

private theorem ec41470_4531_1_510 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_486 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_4531_1_22) ec41470_4531_1_193 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_486 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_4531_1_22)) (Nat.mul n ec41470_4531_1_193) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_503 p r ec41470_4531_1_22 ec41470_4531_1_193

private theorem ec41470_4531_1_526 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13213372422030150682522468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13213372422030150682522468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13213372422030150682522468) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4531_1_208 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r)

private theorem ec41470_4531_1_527 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r) ec41470_4531_1_208 (ec41470_4531_1_524 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r)

private theorem ec41470_4531_1_528 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13213372422030150682522468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13213372422030150682522468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13213372422030150682522468) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r)

private theorem ec41470_4531_1_529 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13213372422030150682522468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13213372422030150682522468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13213372422030150682522468) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4531_1_208 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r)

private theorem ec41470_4531_1_530 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_4531_1_525 p r)

private theorem ec41470_4531_1_531 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_4531_1_525 p r)

private theorem ec41470_4531_1_532 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec41470_4531_1_525 p r)

private theorem ec41470_4531_1_533 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_4531_1_525 p r)

private theorem ec41470_4531_1_534 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec41470_4531_1_525 p r)

private theorem ec41470_4531_1_535 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_4531_1_525 p r)

private theorem ec41470_4531_1_536 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_4531_1_525 p r)

private theorem ec41470_4531_1_537 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_4531_1_525 p r)

private theorem ec41470_4531_1_538 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_4531_1_525 p r)

private theorem ec41470_4531_1_540 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6747228) ec41470_4531_1_147 (ec41470_4531_1_476 p r) ec41470_4531_1_142 (ec41470_4531_1_472 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_483 p r ec41470_4531_1_142 (ec41470_4531_1_139 p) (ec41470_4531_1_472 p r) (ec41470_4531_1_488 p r)

private theorem ec41470_4531_1_541 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72326844) ec41470_4531_1_146 (ec41470_4531_1_477 p r) ec41470_4531_1_143 (ec41470_4531_1_469 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_487 p r ec41470_4531_1_143 (ec41470_4531_1_252 p) (ec41470_4531_1_469 p r) (ec41470_4531_1_484 p r)

private theorem ec41470_4531_1_543 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_4531_1_186 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec41470_4531_1_35 ec41470_4531_1_259 (Nat.add ec41470_4531_1_88 ec41470_4531_1_106) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_4531_1_186 (nat_lit 0) (ec41470_4531_1_51 ec41470_4531_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec41470_4531_1_275) (ec41470_4531_1_274 ec41470_4531_1_2 ec41470_4531_1_186 ec41470_4531_1_77 ec41470_4531_1_276) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_4531_1_275 ec41470_4531_1_88 ec41470_4531_1_106 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_4531_1_275 ec41470_4531_1_75 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_4531_1_275 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_4531_1_48 (nat_lit 0) ec41470_4531_1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec41470_4531_1_275) (ec41470_4531_1_279 (nat_lit 1) ec41470_4531_1_48 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_4531_1_430) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_4531_1_275 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec41470_4531_1_48) ec41470_4531_1_186 ec41470_4531_1_68 ec41470_4531_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_4531_1_275 ec41470_4531_1_48 ec41470_4531_1_59 (nat_lit 10000000000) (ec41470_4531_1_274 (nat_lit 1) ec41470_4531_1_48 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_4531_1_430)) (ec41470_4531_1_279 ec41470_4531_1_2 ec41470_4531_1_186 ec41470_4531_1_77 ec41470_4531_1_276) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec41470_4531_1_186 ec41470_4531_1_48 Bool.false (nat_lit 10000000000) (nat_lit 0) ec41470_4531_1_154)))

private theorem ec41470_4531_1_545 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_4531_1_33 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_4531_1_186 (ec41470_4531_1_33 p) ec41470_4531_1_543 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1

private theorem ec41470_4531_1_546 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_4531_1_186) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_4531_1_33 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec41470_4531_1_186 (ec41470_4531_1_33 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 ec41470_4531_1_543

private theorem ec41470_4531_1_547 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4531_1_33 p) ec41470_4531_1_28) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_4531_1_99 p).1 (ec41470_4531_1_545 p)

private theorem ec41470_4531_1_548 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_4531_1_238 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_4531_1_120 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 512) (nat_lit 1))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_4531_1_238 p) (ec41470_4531_1_120 p) Bool.false (nat_lit 512) (nat_lit 1) (ec41470_4531_1_231 p) ((by decide +kernel))).1 (ec41470_4531_1_547 p)

private theorem ec41470_4531_1_549 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72326844) ec41470_4531_1_146 (ec41470_4531_1_477 p r) ec41470_4531_1_133 (ec41470_4531_1_461 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_487 p r ec41470_4531_1_133 (ec41470_4531_1_137 p) (ec41470_4531_1_461 p r) (ec41470_4531_1_541 p r)

private theorem ec41470_4531_1_550 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6747228) ec41470_4531_1_147 (ec41470_4531_1_476 p r) ec41470_4531_1_128 (ec41470_4531_1_460 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_483 p r ec41470_4531_1_128 (ec41470_4531_1_252 p) (ec41470_4531_1_460 p r) (ec41470_4531_1_540 p r)

private theorem ec41470_4531_1_551 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r) ec41470_4531_1_197 (ec41470_4531_1_523 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_528 p r ec41470_4531_1_197 (ec41470_4531_1_55 p) (ec41470_4531_1_523 p r) (ec41470_4531_1_527 p r)

private theorem ec41470_4531_1_552 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72326844) ec41470_4531_1_146 (ec41470_4531_1_477 p r) ec41470_4531_1_116 (ec41470_4531_1_453 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_487 p r ec41470_4531_1_116 (ec41470_4531_1_38 p r) (ec41470_4531_1_453 p) (ec41470_4531_1_549 p r)

private theorem ec41470_4531_1_553 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6747228) ec41470_4531_1_147 (ec41470_4531_1_476 p r) ec41470_4531_1_118 (ec41470_4531_1_454 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_483 p r ec41470_4531_1_118 (ec41470_4531_1_38 p r) (ec41470_4531_1_454 p) (ec41470_4531_1_550 p r)

private theorem ec41470_4531_1_554 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72326844) ec41470_4531_1_146 (ec41470_4531_1_477 p r) ec41470_4531_1_113 (ec41470_4531_1_443 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_487 p r ec41470_4531_1_113 (ec41470_4531_1_52 p) (ec41470_4531_1_443 p) (ec41470_4531_1_552 p r)

private theorem ec41470_4531_1_555 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72326844) ec41470_4531_1_146 (ec41470_4531_1_477 p r)) (ec41470_4531_1_52 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4531_1_146 ec41470_4531_1_113) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_489 p r ec41470_4531_1_113 (ec41470_4531_1_52 p) (ec41470_4531_1_443 p) (ec41470_4531_1_552 p r)

private theorem ec41470_4531_1_556 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6747228) ec41470_4531_1_147 (ec41470_4531_1_476 p r)) (ec41470_4531_1_52 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4531_1_147 ec41470_4531_1_111) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_485 p r ec41470_4531_1_111 (ec41470_4531_1_52 p) (ec41470_4531_1_446 p) (ec41470_4531_1_553 p r)

private theorem ec41470_4531_1_557 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6747228) ec41470_4531_1_147 (ec41470_4531_1_476 p r) ec41470_4531_1_111 (ec41470_4531_1_446 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_483 p r ec41470_4531_1_111 (ec41470_4531_1_52 p) (ec41470_4531_1_446 p) (ec41470_4531_1_553 p r)

private theorem ec41470_4531_1_558 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72326844) ec41470_4531_1_146 (ec41470_4531_1_477 p r) ec41470_4531_1_104 (ec41470_4531_1_421 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_487 p r ec41470_4531_1_104 ec41470_4531_1_192 (ec41470_4531_1_421 p) (ec41470_4531_1_554 p r)

private theorem ec41470_4531_1_559 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6747228) ec41470_4531_1_147 (ec41470_4531_1_476 p r) ec41470_4531_1_102 (ec41470_4531_1_419 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_483 p r ec41470_4531_1_102 ec41470_4531_1_192 (ec41470_4531_1_419 p) (ec41470_4531_1_557 p r)

private theorem ec41470_4531_1_560 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r) ec41470_4531_1_187 (ec41470_4531_1_518 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_528 p r ec41470_4531_1_187 (ec41470_4531_1_251 p) (ec41470_4531_1_518 p r) (ec41470_4531_1_551 p r)

private theorem ec41470_4531_1_561 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72326844) ec41470_4531_1_146 (ec41470_4531_1_477 p r) ec41470_4531_1_95 (ec41470_4531_1_408 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_487 p r ec41470_4531_1_95 ec41470_4531_1_21 (ec41470_4531_1_408 p) (ec41470_4531_1_558 p r)

private theorem ec41470_4531_1_562 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6747228) ec41470_4531_1_147 (ec41470_4531_1_476 p r) ec41470_4531_1_96 (ec41470_4531_1_409 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_483 p r ec41470_4531_1_96 ec41470_4531_1_21 (ec41470_4531_1_409 p) (ec41470_4531_1_559 p r)

private theorem ec41470_4531_1_563 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72326844) ec41470_4531_1_146 (ec41470_4531_1_477 p r) ec41470_4531_1_93 (ec41470_4531_1_383 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_487 p r ec41470_4531_1_93 ec41470_4531_1_24 (ec41470_4531_1_383 p) (ec41470_4531_1_561 p r)

private theorem ec41470_4531_1_564 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6747228) ec41470_4531_1_147 (ec41470_4531_1_476 p r) ec41470_4531_1_91 (ec41470_4531_1_384 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_483 p r ec41470_4531_1_91 ec41470_4531_1_24 (ec41470_4531_1_384 p) (ec41470_4531_1_562 p r)

private theorem ec41470_4531_1_565 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r) ec41470_4531_1_184 (ec41470_4531_1_516 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_528 p r ec41470_4531_1_184 (ec41470_4531_1_136 p) (ec41470_4531_1_516 p r) (ec41470_4531_1_560 p r)

private theorem ec41470_4531_1_566 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72326844) ec41470_4531_1_146 (ec41470_4531_1_477 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_4531_1_22) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4531_1_146 ec41470_4531_1_80) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_482 p r ec41470_4531_1_80 ec41470_4531_1_22 (ec41470_4531_1_359 p) (ec41470_4531_1_563 p r)

private theorem ec41470_4531_1_567 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72326844) ec41470_4531_1_146 (ec41470_4531_1_477 p r) ec41470_4531_1_80 (ec41470_4531_1_359 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_487 p r ec41470_4531_1_80 ec41470_4531_1_22 (ec41470_4531_1_359 p) (ec41470_4531_1_563 p r)

private theorem ec41470_4531_1_568 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6747228) ec41470_4531_1_147 (ec41470_4531_1_476 p r)) ec41470_4531_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4531_1_147 ec41470_4531_1_79) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_485 p r ec41470_4531_1_79 ec41470_4531_1_22 (ec41470_4531_1_361 p) (ec41470_4531_1_564 p r)

private theorem ec41470_4531_1_569 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6747228) ec41470_4531_1_147 (ec41470_4531_1_476 p r) ec41470_4531_1_79 (ec41470_4531_1_361 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_483 p r ec41470_4531_1_79 ec41470_4531_1_22 (ec41470_4531_1_361 p) (ec41470_4531_1_564 p r)

private theorem ec41470_4531_1_570 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72326844) ec41470_4531_1_146 (ec41470_4531_1_477 p r) ec41470_4531_1_73 (ec41470_4531_1_330 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_487 p r ec41470_4531_1_73 ec41470_4531_1_20 (ec41470_4531_1_330 p) (ec41470_4531_1_567 p r)

private theorem ec41470_4531_1_571 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6747228) ec41470_4531_1_147 (ec41470_4531_1_476 p r) ec41470_4531_1_74 (ec41470_4531_1_333 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_483 p r ec41470_4531_1_74 ec41470_4531_1_20 (ec41470_4531_1_333 p) (ec41470_4531_1_569 p r)

private theorem ec41470_4531_1_572 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72326844) ec41470_4531_1_146 (ec41470_4531_1_477 p r) ec41470_4531_1_56 (ec41470_4531_1_294 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_487 p r ec41470_4531_1_56 ec41470_4531_1_25 (ec41470_4531_1_294 p) (ec41470_4531_1_570 p r)

private theorem ec41470_4531_1_573 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6747228) ec41470_4531_1_147 (ec41470_4531_1_476 p r) ec41470_4531_1_58 (ec41470_4531_1_295 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_483 p r ec41470_4531_1_58 ec41470_4531_1_25 (ec41470_4531_1_295 p) (ec41470_4531_1_571 p r)

private theorem ec41470_4531_1_574 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r) ec41470_4531_1_173 (ec41470_4531_1_513 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_528 p r ec41470_4531_1_173 (ec41470_4531_1_140 p) (ec41470_4531_1_513 p r) (ec41470_4531_1_565 p r)

private theorem ec41470_4531_1_575 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72326844) ec41470_4531_1_146 (ec41470_4531_1_477 p r) ec41470_4531_1_42 (ec41470_4531_1_199 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_487 p r ec41470_4531_1_42 ec41470_4531_1_117 (ec41470_4531_1_199 p) (ec41470_4531_1_572 p r)

private theorem ec41470_4531_1_576 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72326844) ec41470_4531_1_146 (ec41470_4531_1_477 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_4531_1_117) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4531_1_146 ec41470_4531_1_42) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_482 p r ec41470_4531_1_42 ec41470_4531_1_117 (ec41470_4531_1_199 p) (ec41470_4531_1_572 p r)

private theorem ec41470_4531_1_577 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6747228) ec41470_4531_1_147 (ec41470_4531_1_476 p r) ec41470_4531_1_34 (ec41470_4531_1_198 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_483 p r ec41470_4531_1_34 ec41470_4531_1_117 (ec41470_4531_1_198 p) (ec41470_4531_1_573 p r)

private theorem ec41470_4531_1_578 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6747228) ec41470_4531_1_147 (ec41470_4531_1_476 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_4531_1_117) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4531_1_147 ec41470_4531_1_34) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_480 p r ec41470_4531_1_34 ec41470_4531_1_117 (ec41470_4531_1_198 p) (ec41470_4531_1_573 p r)

private theorem ec41470_4531_1_579 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72326844) ec41470_4531_1_146 (ec41470_4531_1_477 p r) ec41470_4531_1_6 ec41470_4531_1_82 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_487 p r ec41470_4531_1_6 (ec41470_4531_1_138 p) ec41470_4531_1_82 (ec41470_4531_1_575 p r)

private theorem ec41470_4531_1_580 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6747228) ec41470_4531_1_147 (ec41470_4531_1_476 p r) ec41470_4531_1_15 ec41470_4531_1_84 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_483 p r ec41470_4531_1_15 (ec41470_4531_1_138 p) ec41470_4531_1_84 (ec41470_4531_1_577 p r)

private theorem ec41470_4531_1_581 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r) ec41470_4531_1_166 (ec41470_4531_1_512 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_528 p r ec41470_4531_1_166 (ec41470_4531_1_41 p r) (ec41470_4531_1_512 p) (ec41470_4531_1_574 p r)

private theorem ec41470_4531_1_582 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r)) (ec41470_4531_1_52 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4531_1_208 ec41470_4531_1_156) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_526 p r ec41470_4531_1_156 (ec41470_4531_1_52 p) (ec41470_4531_1_509 p) (ec41470_4531_1_581 p r)

private theorem ec41470_4531_1_583 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r) ec41470_4531_1_156 (ec41470_4531_1_509 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_528 p r ec41470_4531_1_156 (ec41470_4531_1_52 p) (ec41470_4531_1_509 p) (ec41470_4531_1_581 p r)

private theorem ec41470_4531_1_584 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 214) (ec41470_4531_1_52 p)) (Nat.mul (nat_lit 214) ec41470_4531_1_304) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_538 p r (ec41470_4531_1_52 p) ec41470_4531_1_304 (nat_lit 214) (ec41470_4531_1_582 p r)

private theorem ec41470_4531_1_585 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec41470_4531_1_52 p))) (Nat.mul (nat_lit 300) ec41470_4531_1_303) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_537 p r (ec41470_4531_1_52 p) ec41470_4531_1_303 (nat_lit 300) (ec41470_4531_1_529 p r ec41470_4531_1_156 (ec41470_4531_1_52 p) (ec41470_4531_1_509 p) (ec41470_4531_1_581 p r))

private theorem ec41470_4531_1_586 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_4531_1_24 ec41470_4531_1_49 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.add ec41470_4531_1_222 ec41470_4531_1_207) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_497 p r ec41470_4531_1_49 ec41470_4531_1_24 ec41470_4531_1_222 ec41470_4531_1_207 (ec41470_4531_1_503 p r ec41470_4531_1_21 ec41470_4531_1_216 (nat_lit 10) (ec41470_4531_1_482 p r ec41470_4531_1_95 ec41470_4531_1_21 (ec41470_4531_1_408 p) (ec41470_4531_1_558 p r))) (ec41470_4531_1_489 p r ec41470_4531_1_93 ec41470_4531_1_24 (ec41470_4531_1_383 p) (ec41470_4531_1_561 p r))

private theorem ec41470_4531_1_587 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.add ec41470_4531_1_222 ec41470_4531_1_207) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_586 p r ec41470_4531_1_66

private theorem ec41470_4531_1_588 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) ec41470_4531_1_403 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.add ec41470_4531_1_360 ec41470_4531_1_403) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_498 p r ec41470_4531_1_360 ec41470_4531_1_403 Bool.false Bool.false (ec41470_4531_1_501 p r ec41470_4531_1_355 Bool.false (nat_lit 223999) (ec41470_4531_1_500 p r ec41470_4531_1_192 (ec41470_4531_1_52 p) ec41470_4531_1_228 ec41470_4531_1_234 (ec41470_4531_1_482 p r ec41470_4531_1_104 ec41470_4531_1_192 (ec41470_4531_1_421 p) (ec41470_4531_1_554 p r)) (ec41470_4531_1_555 p r) (ec41470_4531_1_546 p)))

private theorem ec41470_4531_1_589 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_4531_1_24 ec41470_4531_1_49 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.add ec41470_4531_1_227 ec41470_4531_1_205) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_495 p r ec41470_4531_1_49 ec41470_4531_1_24 ec41470_4531_1_227 ec41470_4531_1_205 (ec41470_4531_1_493 p r ec41470_4531_1_21 ec41470_4531_1_213 (nat_lit 10) (ec41470_4531_1_480 p r ec41470_4531_1_96 ec41470_4531_1_21 (ec41470_4531_1_409 p) (ec41470_4531_1_559 p r))) (ec41470_4531_1_485 p r ec41470_4531_1_91 ec41470_4531_1_24 (ec41470_4531_1_384 p) (ec41470_4531_1_562 p r))

private theorem ec41470_4531_1_590 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.add ec41470_4531_1_227 ec41470_4531_1_205) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_589 p r ec41470_4531_1_66

private theorem ec41470_4531_1_591 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) ec41470_4531_1_378 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.add ec41470_4531_1_358 ec41470_4531_1_378) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_494 p r ec41470_4531_1_358 ec41470_4531_1_378 Bool.false Bool.true (ec41470_4531_1_491 p r ec41470_4531_1_354 Bool.false (nat_lit 19199) (ec41470_4531_1_490 p r ec41470_4531_1_192 (ec41470_4531_1_52 p) ec41470_4531_1_221 ec41470_4531_1_233 (ec41470_4531_1_480 p r ec41470_4531_1_102 ec41470_4531_1_192 (ec41470_4531_1_419 p) (ec41470_4531_1_557 p r)) (ec41470_4531_1_556 p r) (ec41470_4531_1_546 p)))

private theorem ec41470_4531_1_592 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r) ec41470_4531_1_149 (ec41470_4531_1_478 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_528 p r ec41470_4531_1_149 (ec41470_4531_1_135 p) (ec41470_4531_1_478 p) (ec41470_4531_1_583 p r)

private theorem ec41470_4531_1_593 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r)) (ec41470_4531_1_135 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4531_1_208 ec41470_4531_1_149) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_526 p r ec41470_4531_1_149 (ec41470_4531_1_135 p) (ec41470_4531_1_478 p) (ec41470_4531_1_583 p r)

private theorem ec41470_4531_1_594 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_4531_1_135 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4531_1_208 ec41470_4531_1_149) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_529 p r ec41470_4531_1_149 (ec41470_4531_1_135 p) (ec41470_4531_1_478 p) (ec41470_4531_1_583 p r)

private theorem ec41470_4531_1_595 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.mul (Nat.succ (nat_lit 209715199999)) ec41470_4531_1_425) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_536 p r ec41470_4531_1_425 Bool.false (nat_lit 209715199999) (ec41470_4531_1_531 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec41470_4531_1_55 p)) (ec41470_4531_1_136 p) ec41470_4531_1_337 ec41470_4531_1_317 (ec41470_4531_1_537 p r (ec41470_4531_1_55 p) ec41470_4531_1_324 (nat_lit 10000) (ec41470_4531_1_529 p r ec41470_4531_1_197 (ec41470_4531_1_55 p) (ec41470_4531_1_523 p r) (ec41470_4531_1_527 p r))) (ec41470_4531_1_526 p r ec41470_4531_1_184 (ec41470_4531_1_136 p) (ec41470_4531_1_516 p r) (ec41470_4531_1_560 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec41470_4531_1_29 p) ec41470_4531_1_31 ((by decide +kernel))).2.2.1)

private theorem ec41470_4531_1_596 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.mul (Nat.succ (nat_lit 223999)) ec41470_4531_1_350) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_501 p r ec41470_4531_1_350 Bool.false (nat_lit 223999) (ec41470_4531_1_587 p r)

private theorem ec41470_4531_1_597 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_4531_1_192 ec41470_4531_1_25 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.add ec41470_4531_1_177 ec41470_4531_1_230) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_497 p r ec41470_4531_1_25 ec41470_4531_1_192 ec41470_4531_1_177 ec41470_4531_1_230 (ec41470_4531_1_482 p r ec41470_4531_1_56 ec41470_4531_1_25 (ec41470_4531_1_294 p) (ec41470_4531_1_570 p r)) (ec41470_4531_1_489 p r ec41470_4531_1_104 ec41470_4531_1_192 (ec41470_4531_1_421 p) (ec41470_4531_1_554 p r))

private theorem ec41470_4531_1_598 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.mul (Nat.succ (nat_lit 19199)) ec41470_4531_1_347) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_491 p r ec41470_4531_1_347 Bool.false (nat_lit 19199) (ec41470_4531_1_590 p r)

private theorem ec41470_4531_1_599 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_4531_1_192 ec41470_4531_1_25 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.add ec41470_4531_1_182 ec41470_4531_1_229) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_495 p r ec41470_4531_1_25 ec41470_4531_1_192 ec41470_4531_1_182 ec41470_4531_1_229 (ec41470_4531_1_480 p r ec41470_4531_1_58 ec41470_4531_1_25 (ec41470_4531_1_295 p) (ec41470_4531_1_571 p r)) (ec41470_4531_1_485 p r ec41470_4531_1_102 ec41470_4531_1_192 (ec41470_4531_1_419 p) (ec41470_4531_1_557 p r))

private theorem ec41470_4531_1_600 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.add ec41470_4531_1_177 ec41470_4531_1_230) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_597 p r ec41470_4531_1_302

private theorem ec41470_4531_1_601 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.add ec41470_4531_1_182 ec41470_4531_1_229) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_599 p r ec41470_4531_1_302

private theorem ec41470_4531_1_602 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) (ec41470_4531_1_140 p) ec41470_4531_1_311 → @Eq Real (ec41470_4531_1_140 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec41470_4531_1_52 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_307 ec41470_4531_1_311) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_531 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec41470_4531_1_52 p)) (ec41470_4531_1_140 p) ec41470_4531_1_307 ec41470_4531_1_311 (ec41470_4531_1_585 p r)

private theorem ec41470_4531_1_603 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_486 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_4531_1_45 ec41470_4531_1_24)) (Nat.add ec41470_4531_1_206 ec41470_4531_1_201) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_492 p r ec41470_4531_1_45 ec41470_4531_1_24 ec41470_4531_1_206 ec41470_4531_1_201 (ec41470_4531_1_510 p r (nat_lit 10) (ec41470_4531_1_566 p r)) (ec41470_4531_1_482 p r ec41470_4531_1_93 ec41470_4531_1_24 (ec41470_4531_1_383 p) (ec41470_4531_1_561 p r))

private theorem ec41470_4531_1_604 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.mul (Nat.succ (nat_lit 223999)) ec41470_4531_1_331) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_501 p r ec41470_4531_1_331 Bool.false (nat_lit 223999) (ec41470_4531_1_600 p r)

private theorem ec41470_4531_1_605 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_481 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_4531_1_45 ec41470_4531_1_24)) (Nat.add ec41470_4531_1_203 ec41470_4531_1_200) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec41470_4531_1_481 p r) ec41470_4531_1_45 ec41470_4531_1_24 ec41470_4531_1_203 ec41470_4531_1_200 (ec41470_4531_1_493 p r ec41470_4531_1_22 ec41470_4531_1_195 (nat_lit 10) (ec41470_4531_1_480 p r ec41470_4531_1_79 ec41470_4531_1_22 (ec41470_4531_1_361 p) (ec41470_4531_1_564 p r))) (ec41470_4531_1_480 p r ec41470_4531_1_91 ec41470_4531_1_24 (ec41470_4531_1_384 p) (ec41470_4531_1_562 p r))

private theorem ec41470_4531_1_606 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.mul (Nat.succ (nat_lit 19199)) ec41470_4531_1_327) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_491 p r ec41470_4531_1_327 Bool.false (nat_lit 19199) (ec41470_4531_1_601 p r)

private theorem ec41470_4531_1_607 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) ec41470_4531_1_22 ec41470_4531_1_273 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_4531_1_135 p) ec41470_4531_1_22) (Nat.add ec41470_4531_1_296 ec41470_4531_1_273) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_534 p r (ec41470_4531_1_135 p) ec41470_4531_1_22 ec41470_4531_1_296 ec41470_4531_1_273 (ec41470_4531_1_593 p r)

private theorem ec41470_4531_1_608 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 214) (ec41470_4531_1_52 p)) ec41470_4531_1_308 → @Eq Real (ec41470_4531_1_135 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 214) (ec41470_4531_1_52 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_299 ec41470_4531_1_308) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_532 p r (ec41470_4531_1_135 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 214) (ec41470_4531_1_52 p)) ec41470_4531_1_299 ec41470_4531_1_308 (ec41470_4531_1_594 p r)

private theorem ec41470_4531_1_609 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_4531_1_138 p) (ec41470_4531_1_71 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.add ec41470_4531_1_247 ec41470_4531_1_162) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_497 p r (ec41470_4531_1_71 p) (ec41470_4531_1_138 p) ec41470_4531_1_247 ec41470_4531_1_162 (ec41470_4531_1_503 p r (ec41470_4531_1_52 p) ec41470_4531_1_236 (nat_lit 196) (ec41470_4531_1_482 p r ec41470_4531_1_113 (ec41470_4531_1_52 p) (ec41470_4531_1_443 p) (ec41470_4531_1_552 p r))) (ec41470_4531_1_489 p r ec41470_4531_1_6 (ec41470_4531_1_138 p) ec41470_4531_1_82 (ec41470_4531_1_575 p r))

private theorem ec41470_4531_1_610 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.add ec41470_4531_1_247 ec41470_4531_1_162) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_609 p r (ec41470_4531_1_100 p)

private theorem ec41470_4531_1_611 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_4531_1_138 p) (ec41470_4531_1_71 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.add ec41470_4531_1_163 ec41470_4531_1_249) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_504 p r (ec41470_4531_1_138 p) (ec41470_4531_1_71 p) ec41470_4531_1_163 ec41470_4531_1_249 (ec41470_4531_1_480 p r ec41470_4531_1_15 (ec41470_4531_1_138 p) ec41470_4531_1_84 (ec41470_4531_1_577 p r)) (ec41470_4531_1_505 p r (ec41470_4531_1_52 p) ec41470_4531_1_233 (nat_lit 196) (ec41470_4531_1_556 p r))

private theorem ec41470_4531_1_612 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.add ec41470_4531_1_163 ec41470_4531_1_249) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_611 p r (ec41470_4531_1_100 p)

private theorem ec41470_4531_1_613 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) ec41470_4531_1_381 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_428 ec41470_4531_1_381) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_530 p r ec41470_4531_1_428 ec41470_4531_1_381 Bool.false Bool.false (ec41470_4531_1_595 p r)

private theorem ec41470_4531_1_614 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r)) ec41470_4531_1_192 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4531_1_208 ec41470_4531_1_145) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_526 p r ec41470_4531_1_145 ec41470_4531_1_192 (ec41470_4531_1_471 p) (ec41470_4531_1_592 p r)

private theorem ec41470_4531_1_615 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r) ec41470_4531_1_145 (ec41470_4531_1_471 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_528 p r ec41470_4531_1_145 ec41470_4531_1_192 (ec41470_4531_1_471 p) (ec41470_4531_1_592 p r)

private theorem ec41470_4531_1_616 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_4531_1_192) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4531_1_208 ec41470_4531_1_145) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_529 p r ec41470_4531_1_145 ec41470_4531_1_192 (ec41470_4531_1_471 p) (ec41470_4531_1_592 p r)

private theorem ec41470_4531_1_617 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_486 p r) ec41470_4531_1_25 ec41470_4531_1_185 → @Eq Real ec41470_4531_1_25 ec41470_4531_1_78 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.add ec41470_4531_1_339 ec41470_4531_1_185) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_497 p r ec41470_4531_1_78 ec41470_4531_1_25 ec41470_4531_1_339 ec41470_4531_1_185 (ec41470_4531_1_603 p r)

private theorem ec41470_4531_1_618 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_481 p r) ec41470_4531_1_25 ec41470_4531_1_179 → @Eq Real ec41470_4531_1_25 ec41470_4531_1_78 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.add ec41470_4531_1_338 ec41470_4531_1_179) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_495 p r ec41470_4531_1_78 ec41470_4531_1_25 ec41470_4531_1_338 ec41470_4531_1_179 (ec41470_4531_1_605 p r)

private theorem ec41470_4531_1_619 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) ec41470_4531_1_397 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.add ec41470_4531_1_341 ec41470_4531_1_397) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_498 p r ec41470_4531_1_341 ec41470_4531_1_397 Bool.false Bool.false (ec41470_4531_1_604 p r)

private theorem ec41470_4531_1_620 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) ec41470_4531_1_400 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.add ec41470_4531_1_342 ec41470_4531_1_400) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_494 p r ec41470_4531_1_342 ec41470_4531_1_400 Bool.false Bool.false (ec41470_4531_1_606 p r)

private theorem ec41470_4531_1_621 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.mul (Nat.succ (nat_lit 1599)) ec41470_4531_1_329) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_501 p r ec41470_4531_1_329 Bool.false (nat_lit 1599) (ec41470_4531_1_610 p r)

private theorem ec41470_4531_1_622 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.mul (Nat.succ (nat_lit 799)) ec41470_4531_1_326) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_491 p r ec41470_4531_1_326 Bool.false (nat_lit 799) (ec41470_4531_1_612 p r)

private theorem ec41470_4531_1_623 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.add ec41470_4531_1_377 ec41470_4531_1_371) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_498 p r ec41470_4531_1_377 ec41470_4531_1_371 Bool.false Bool.false (ec41470_4531_1_501 p r ec41470_4531_1_370 Bool.false (nat_lit 1599) (ec41470_4531_1_497 p r (ec41470_4531_1_252 p) (ec41470_4531_1_38 p r) ec41470_4531_1_268 ec41470_4531_1_244 (ec41470_4531_1_482 p r ec41470_4531_1_143 (ec41470_4531_1_252 p) (ec41470_4531_1_469 p r) (ec41470_4531_1_484 p r)) (ec41470_4531_1_489 p r ec41470_4531_1_116 (ec41470_4531_1_38 p r) (ec41470_4531_1_453 p) (ec41470_4531_1_549 p r)) (ec41470_4531_1_271 p r))) (ec41470_4531_1_501 p r ec41470_4531_1_366 Bool.false (nat_lit 1599) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec41470_4531_1_486 p r) (ec41470_4531_1_137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 56) (ec41470_4531_1_52 p)) ec41470_4531_1_257 ec41470_4531_1_246 (ec41470_4531_1_482 p r ec41470_4531_1_133 (ec41470_4531_1_137 p) (ec41470_4531_1_461 p r) (ec41470_4531_1_541 p r)) (ec41470_4531_1_502 p r (ec41470_4531_1_52 p) ec41470_4531_1_234 (nat_lit 56) (ec41470_4531_1_555 p r)) (ec41470_4531_1_53 p ec41470_4531_1_39 ((by decide +kernel))).2.2.1))

private theorem ec41470_4531_1_624 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.add ec41470_4531_1_372 ec41470_4531_1_379) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_494 p r ec41470_4531_1_372 ec41470_4531_1_379 Bool.false Bool.false (ec41470_4531_1_491 p r ec41470_4531_1_365 Bool.false (nat_lit 799) (ec41470_4531_1_504 p r (ec41470_4531_1_38 p r) (ec41470_4531_1_252 p) ec41470_4531_1_243 ec41470_4531_1_254 (ec41470_4531_1_480 p r ec41470_4531_1_118 (ec41470_4531_1_38 p r) (ec41470_4531_1_454 p) (ec41470_4531_1_550 p r)) (ec41470_4531_1_485 p r ec41470_4531_1_128 (ec41470_4531_1_252 p) (ec41470_4531_1_460 p r) (ec41470_4531_1_540 p r)) (ec41470_4531_1_271 p r))) (ec41470_4531_1_491 p r ec41470_4531_1_369 Bool.false (nat_lit 799) (ec41470_4531_1_495 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 220) (ec41470_4531_1_52 p)) (ec41470_4531_1_139 p) ec41470_4531_1_245 ec41470_4531_1_262 (ec41470_4531_1_493 p r (ec41470_4531_1_52 p) ec41470_4531_1_232 (nat_lit 220) (ec41470_4531_1_480 p r ec41470_4531_1_111 (ec41470_4531_1_52 p) (ec41470_4531_1_446 p) (ec41470_4531_1_553 p r))) (ec41470_4531_1_485 p r ec41470_4531_1_142 (ec41470_4531_1_139 p) (ec41470_4531_1_472 p r) (ec41470_4531_1_488 p r)) (ec41470_4531_1_97 p).2.1))

private theorem ec41470_4531_1_625 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_4531_1_20 ec41470_4531_1_46 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.add ec41470_4531_1_209 ec41470_4531_1_189) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_497 p r ec41470_4531_1_46 ec41470_4531_1_20 ec41470_4531_1_209 ec41470_4531_1_189 (ec41470_4531_1_510 p r (nat_lit 9) (ec41470_4531_1_566 p r)) (ec41470_4531_1_489 p r ec41470_4531_1_73 ec41470_4531_1_20 (ec41470_4531_1_330 p) (ec41470_4531_1_567 p r))

private theorem ec41470_4531_1_626 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.add ec41470_4531_1_209 ec41470_4531_1_189) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_625 p r ec41470_4531_1_65

private theorem ec41470_4531_1_627 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_4531_1_20 ec41470_4531_1_46 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.add ec41470_4531_1_190 ec41470_4531_1_202) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_504 p r ec41470_4531_1_20 ec41470_4531_1_46 ec41470_4531_1_190 ec41470_4531_1_202 (ec41470_4531_1_480 p r ec41470_4531_1_74 ec41470_4531_1_20 (ec41470_4531_1_333 p) (ec41470_4531_1_569 p r)) (ec41470_4531_1_505 p r ec41470_4531_1_22 ec41470_4531_1_194 (nat_lit 9) (ec41470_4531_1_568 p r))

private theorem ec41470_4531_1_628 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.add ec41470_4531_1_190 ec41470_4531_1_202) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_627 p r ec41470_4531_1_65

private theorem ec41470_4531_1_629 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) ec41470_4531_1_314 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.add ec41470_4531_1_344 ec41470_4531_1_314) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_498 p r ec41470_4531_1_344 ec41470_4531_1_314 Bool.false Bool.false (ec41470_4531_1_621 p r)

private theorem ec41470_4531_1_630 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) ec41470_4531_1_313 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.add ec41470_4531_1_340 ec41470_4531_1_313) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_494 p r ec41470_4531_1_340 ec41470_4531_1_313 Bool.false Bool.false (ec41470_4531_1_622 p r)

private theorem ec41470_4531_1_631 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) (ec41470_4531_1_52 p) ec41470_4531_1_304 → @LE.le Real Real.instLE ec41470_4531_1_192 (ec41470_4531_1_52 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_291 ec41470_4531_1_304) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_533 p r ec41470_4531_1_192 (ec41470_4531_1_52 p) ec41470_4531_1_291 ec41470_4531_1_304 (ec41470_4531_1_616 p r)

private theorem ec41470_4531_1_632 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE ec41470_4531_1_129 ec41470_4531_1_47 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.add ec41470_4531_1_183 ec41470_4531_1_219) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_500 p r ec41470_4531_1_129 ec41470_4531_1_47 ec41470_4531_1_183 ec41470_4531_1_219 (ec41470_4531_1_503 p r ec41470_4531_1_117 ec41470_4531_1_171 (nat_lit 594) (ec41470_4531_1_576 p r)) (ec41470_4531_1_502 p r ec41470_4531_1_21 ec41470_4531_1_214 (nat_lit 256) (ec41470_4531_1_489 p r ec41470_4531_1_95 ec41470_4531_1_21 (ec41470_4531_1_408 p) (ec41470_4531_1_558 p r)))

private theorem ec41470_4531_1_633 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.add ec41470_4531_1_183 ec41470_4531_1_219) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_632 p r ec41470_4531_1_89

private theorem ec41470_4531_1_634 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE ec41470_4531_1_129 ec41470_4531_1_47 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.add ec41470_4531_1_181 ec41470_4531_1_220) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_490 p r ec41470_4531_1_129 ec41470_4531_1_47 ec41470_4531_1_181 ec41470_4531_1_220 (ec41470_4531_1_493 p r ec41470_4531_1_117 ec41470_4531_1_170 (nat_lit 594) (ec41470_4531_1_578 p r)) (ec41470_4531_1_505 p r ec41470_4531_1_21 ec41470_4531_1_217 (nat_lit 256) (ec41470_4531_1_485 p r ec41470_4531_1_96 ec41470_4531_1_21 (ec41470_4531_1_409 p) (ec41470_4531_1_559 p r)))

private theorem ec41470_4531_1_635 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.add ec41470_4531_1_181 ec41470_4531_1_220) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_634 p r ec41470_4531_1_89

private theorem ec41470_4531_1_636 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_4531_1_23 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4531_1_208 ec41470_4531_1_130) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_529 p r ec41470_4531_1_130 (ec41470_4531_1_23 p) (ec41470_4531_1_468 p) (ec41470_4531_1_615 p r)

private theorem ec41470_4531_1_637 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r)) (ec41470_4531_1_23 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4531_1_208 ec41470_4531_1_130) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_526 p r ec41470_4531_1_130 (ec41470_4531_1_23 p) (ec41470_4531_1_468 p) (ec41470_4531_1_615 p r)

private theorem ec41470_4531_1_638 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r) ec41470_4531_1_130 (ec41470_4531_1_468 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_528 p r ec41470_4531_1_130 (ec41470_4531_1_23 p) (ec41470_4531_1_468 p) (ec41470_4531_1_615 p r)

private theorem ec41470_4531_1_639 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.mul (Nat.succ (nat_lit 1599)) ec41470_4531_1_321) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_501 p r ec41470_4531_1_321 Bool.false (nat_lit 1599) (ec41470_4531_1_626 p r)

private theorem ec41470_4531_1_640 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_4531_1_22 ec41470_4531_1_117 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.add ec41470_4531_1_171 ec41470_4531_1_196) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_497 p r ec41470_4531_1_117 ec41470_4531_1_22 ec41470_4531_1_171 ec41470_4531_1_196 (ec41470_4531_1_576 p r) (ec41470_4531_1_489 p r ec41470_4531_1_80 ec41470_4531_1_22 (ec41470_4531_1_359 p) (ec41470_4531_1_563 p r))

private theorem ec41470_4531_1_641 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.add ec41470_4531_1_171 ec41470_4531_1_196) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_640 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec41470_4531_1_642 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.mul (Nat.succ (nat_lit 799)) ec41470_4531_1_318) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_491 p r ec41470_4531_1_318 Bool.false (nat_lit 799) (ec41470_4531_1_628 p r)

private theorem ec41470_4531_1_643 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (ec41470_4531_1_41 p r) (ec41470_4531_1_251 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_310 ec41470_4531_1_320) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_533 p r (ec41470_4531_1_41 p r) (ec41470_4531_1_251 p) ec41470_4531_1_310 ec41470_4531_1_320 (ec41470_4531_1_529 p r ec41470_4531_1_166 (ec41470_4531_1_41 p r) (ec41470_4531_1_512 p) (ec41470_4531_1_574 p r)) (ec41470_4531_1_526 p r ec41470_4531_1_187 (ec41470_4531_1_251 p) (ec41470_4531_1_518 p r) (ec41470_4531_1_551 p r))

private theorem ec41470_4531_1_644 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_4531_1_22 ec41470_4531_1_117 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.add ec41470_4531_1_170 ec41470_4531_1_194) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_495 p r ec41470_4531_1_117 ec41470_4531_1_22 ec41470_4531_1_170 ec41470_4531_1_194 (ec41470_4531_1_578 p r) (ec41470_4531_1_568 p r)

private theorem ec41470_4531_1_645 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.add ec41470_4531_1_170 ec41470_4531_1_194) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_644 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec41470_4531_1_646 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) ec41470_4531_1_424 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.add ec41470_4531_1_447 ec41470_4531_1_424) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_498 p r ec41470_4531_1_447 ec41470_4531_1_424 Bool.false Bool.false (ec41470_4531_1_623 p r)

private theorem ec41470_4531_1_647 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) ec41470_4531_1_426 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.add ec41470_4531_1_448 ec41470_4531_1_426) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_494 p r ec41470_4531_1_448 ec41470_4531_1_426 Bool.false Bool.false (ec41470_4531_1_624 p r)

private theorem ec41470_4531_1_648 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.mul (Nat.succ (nat_lit 8749)) ec41470_4531_1_325) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_501 p r ec41470_4531_1_325 Bool.false (nat_lit 8749) (ec41470_4531_1_633 p r)

private theorem ec41470_4531_1_649 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.mul (Nat.succ (nat_lit 749)) ec41470_4531_1_328) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_491 p r ec41470_4531_1_328 Bool.false (nat_lit 749) (ec41470_4531_1_635 p r)

private theorem ec41470_4531_1_650 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.mul (Nat.succ (nat_lit 2254399)) ec41470_4531_1_309) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_501 p r ec41470_4531_1_309 Bool.false (nat_lit 2254399) (ec41470_4531_1_641 p r)

private theorem ec41470_4531_1_651 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.mul (Nat.succ (nat_lit 184799)) ec41470_4531_1_306) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_491 p r ec41470_4531_1_306 Bool.false (nat_lit 184799) (ec41470_4531_1_645 p r)

private theorem ec41470_4531_1_652 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) ec41470_4531_1_352 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.add ec41470_4531_1_335 ec41470_4531_1_352) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_498 p r ec41470_4531_1_335 ec41470_4531_1_352 Bool.false Bool.false (ec41470_4531_1_639 p r)

private theorem ec41470_4531_1_653 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) ec41470_4531_1_353 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.add ec41470_4531_1_334 ec41470_4531_1_353) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_494 p r ec41470_4531_1_334 ec41470_4531_1_353 Bool.false Bool.false (ec41470_4531_1_642 p r)

private theorem ec41470_4531_1_654 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec41470_4531_1_23 p))) (Nat.mul (nat_lit 1000) ec41470_4531_1_288) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_537 p r (ec41470_4531_1_23 p) ec41470_4531_1_288 (nat_lit 1000) (ec41470_4531_1_636 p r)

private theorem ec41470_4531_1_655 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_486 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_4531_1_138 p) ec41470_4531_1_20)) (Nat.add ec41470_4531_1_168 ec41470_4531_1_188) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_492 p r (ec41470_4531_1_138 p) ec41470_4531_1_20 ec41470_4531_1_168 ec41470_4531_1_188 (ec41470_4531_1_482 p r ec41470_4531_1_6 (ec41470_4531_1_138 p) ec41470_4531_1_82 (ec41470_4531_1_575 p r)) (ec41470_4531_1_482 p r ec41470_4531_1_73 ec41470_4531_1_20 (ec41470_4531_1_330 p) (ec41470_4531_1_567 p r))

private theorem ec41470_4531_1_656 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_481 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_4531_1_138 p) ec41470_4531_1_20) (Nat.add ec41470_4531_1_169 ec41470_4531_1_191) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec41470_4531_1_481 p r) (ec41470_4531_1_138 p) ec41470_4531_1_20 ec41470_4531_1_169 ec41470_4531_1_191 (ec41470_4531_1_485 p r ec41470_4531_1_15 (ec41470_4531_1_138 p) ec41470_4531_1_84 (ec41470_4531_1_577 p r)) (ec41470_4531_1_485 p r ec41470_4531_1_74 ec41470_4531_1_20 (ec41470_4531_1_333 p) (ec41470_4531_1_569 p r))

private theorem ec41470_4531_1_657 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r) ec41470_4531_1_114 (ec41470_4531_1_458 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_528 p r ec41470_4531_1_114 (ec41470_4531_1_115 p) (ec41470_4531_1_458 p) (ec41470_4531_1_638 p r)

private theorem ec41470_4531_1_658 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r)) (ec41470_4531_1_115 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4531_1_208 ec41470_4531_1_114) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_526 p r ec41470_4531_1_114 (ec41470_4531_1_115 p) (ec41470_4531_1_458 p) (ec41470_4531_1_638 p r)

private theorem ec41470_4531_1_659 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_4531_1_115 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4531_1_208 ec41470_4531_1_114) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_529 p r ec41470_4531_1_114 (ec41470_4531_1_115 p) (ec41470_4531_1_458 p) (ec41470_4531_1_638 p r)

private theorem ec41470_4531_1_660 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) ec41470_4531_1_442 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.add ec41470_4531_1_345 ec41470_4531_1_442) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_498 p r ec41470_4531_1_345 ec41470_4531_1_442 Bool.false Bool.false (ec41470_4531_1_648 p r)

private theorem ec41470_4531_1_661 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) ec41470_4531_1_441 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.add ec41470_4531_1_343 ec41470_4531_1_441) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_494 p r ec41470_4531_1_343 ec41470_4531_1_441 Bool.false Bool.false (ec41470_4531_1_649 p r)

private theorem ec41470_4531_1_662 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_486 p r) (ec41470_4531_1_252 p) ec41470_4531_1_265 → @Eq Real (ec41470_4531_1_252 p) (ec41470_4531_1_160 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.add ec41470_4531_1_297 ec41470_4531_1_265) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_497 p r (ec41470_4531_1_160 p) (ec41470_4531_1_252 p) ec41470_4531_1_297 ec41470_4531_1_265 (ec41470_4531_1_655 p r)

private theorem ec41470_4531_1_663 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) (ec41470_4531_1_115 p) ec41470_4531_1_285 → @Eq Real (ec41470_4531_1_115 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec41470_4531_1_23 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_293 ec41470_4531_1_285) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_531 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec41470_4531_1_23 p)) (ec41470_4531_1_115 p) ec41470_4531_1_293 ec41470_4531_1_285 (ec41470_4531_1_654 p r)

private theorem ec41470_4531_1_664 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) (ec41470_4531_1_41 p r) ec41470_4531_1_305 → @LT.lt Real Real.instLT (ec41470_4531_1_115 p) (ec41470_4531_1_41 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_284 ec41470_4531_1_305) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_535 p r (ec41470_4531_1_115 p) (ec41470_4531_1_41 p r) ec41470_4531_1_284 ec41470_4531_1_305 (ec41470_4531_1_659 p r)

private theorem ec41470_4531_1_665 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r)) ec41470_4531_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4531_1_208 ec41470_4531_1_109) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_526 p r ec41470_4531_1_109 ec41470_4531_1_21 (ec41470_4531_1_452 p) (ec41470_4531_1_657 p r)

private theorem ec41470_4531_1_666 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_4531_1_21) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4531_1_208 ec41470_4531_1_109) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_529 p r ec41470_4531_1_109 ec41470_4531_1_21 (ec41470_4531_1_452 p) (ec41470_4531_1_657 p r)

private theorem ec41470_4531_1_667 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r) ec41470_4531_1_109 (ec41470_4531_1_452 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_528 p r ec41470_4531_1_109 ec41470_4531_1_21 (ec41470_4531_1_452 p) (ec41470_4531_1_657 p r)

private theorem ec41470_4531_1_668 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_4531_1_252 p) (ec41470_4531_1_160 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.add ec41470_4531_1_297 ec41470_4531_1_265) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_662 p r (ec41470_4531_1_489 p r ec41470_4531_1_143 (ec41470_4531_1_252 p) (ec41470_4531_1_469 p r) (ec41470_4531_1_484 p r))

private theorem ec41470_4531_1_669 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_4531_1_21) (Nat.mul (nat_lit 256) ec41470_4531_1_281) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_538 p r ec41470_4531_1_21 ec41470_4531_1_281 (nat_lit 256) (ec41470_4531_1_665 p r)

private theorem ec41470_4531_1_670 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_4531_1_21)) (Nat.mul (nat_lit 10) ec41470_4531_1_282) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_537 p r ec41470_4531_1_21 ec41470_4531_1_282 (nat_lit 10) (ec41470_4531_1_666 p r)

private theorem ec41470_4531_1_671 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r) ec41470_4531_1_101 (ec41470_4531_1_438 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_528 p r ec41470_4531_1_101 (ec41470_4531_1_123 p) (ec41470_4531_1_438 p) (ec41470_4531_1_667 p r)

private theorem ec41470_4531_1_672 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r)) (ec41470_4531_1_123 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4531_1_208 ec41470_4531_1_101) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_526 p r ec41470_4531_1_101 (ec41470_4531_1_123 p) (ec41470_4531_1_438 p) (ec41470_4531_1_667 p r)

private theorem ec41470_4531_1_673 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_4531_1_123 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4531_1_208 ec41470_4531_1_101) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_529 p r ec41470_4531_1_101 (ec41470_4531_1_123 p) (ec41470_4531_1_438 p) (ec41470_4531_1_667 p r)

private theorem ec41470_4531_1_674 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT ec41470_4531_1_63 ec41470_4531_1_127 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.add ec41470_4531_1_164 ec41470_4531_1_178) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_496 p r ec41470_4531_1_63 ec41470_4531_1_127 ec41470_4531_1_164 ec41470_4531_1_178 (ec41470_4531_1_503 p r ec41470_4531_1_48 ec41470_4531_1_158 (nat_lit 69) (ec41470_4531_1_482 p r (nat_lit 1) ec41470_4531_1_48 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 72326844)) (ec41470_4531_1_579 p r))) (ec41470_4531_1_502 p r ec41470_4531_1_117 ec41470_4531_1_174 (nat_lit 100) (ec41470_4531_1_489 p r ec41470_4531_1_42 ec41470_4531_1_117 (ec41470_4531_1_199 p) (ec41470_4531_1_572 p r)))

private theorem ec41470_4531_1_675 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.add ec41470_4531_1_164 ec41470_4531_1_178) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_674 p r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1

private theorem ec41470_4531_1_676 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT ec41470_4531_1_63 ec41470_4531_1_127 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.add ec41470_4531_1_165 ec41470_4531_1_180) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_499 p r ec41470_4531_1_63 ec41470_4531_1_127 ec41470_4531_1_165 ec41470_4531_1_180 (ec41470_4531_1_493 p r ec41470_4531_1_48 ec41470_4531_1_157 (nat_lit 69) (ec41470_4531_1_480 p r (nat_lit 1) ec41470_4531_1_48 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6747228)) (ec41470_4531_1_580 p r))) (ec41470_4531_1_505 p r ec41470_4531_1_117 ec41470_4531_1_172 (nat_lit 100) (ec41470_4531_1_485 p r ec41470_4531_1_34 ec41470_4531_1_117 (ec41470_4531_1_198 p) (ec41470_4531_1_573 p r)))

private theorem ec41470_4531_1_677 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.add ec41470_4531_1_165 ec41470_4531_1_180) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_676 p r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1

private theorem ec41470_4531_1_678 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_4531_1_252 p) (ec41470_4531_1_160 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.add ec41470_4531_1_253 ec41470_4531_1_298) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_504 p r (ec41470_4531_1_252 p) (ec41470_4531_1_160 p) ec41470_4531_1_253 ec41470_4531_1_298 (ec41470_4531_1_480 p r ec41470_4531_1_128 (ec41470_4531_1_252 p) (ec41470_4531_1_460 p r) (ec41470_4531_1_540 p r)) (ec41470_4531_1_656 p r)

private theorem ec41470_4531_1_679 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.mul (Nat.succ (nat_lit 74518)) ec41470_4531_1_290) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_501 p r ec41470_4531_1_290 Bool.true (nat_lit 74518) (ec41470_4531_1_675 p r)

private theorem ec41470_4531_1_680 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.mul (Nat.succ (nat_lit 6302)) ec41470_4531_1_292) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_491 p r ec41470_4531_1_292 Bool.true (nat_lit 6302) (ec41470_4531_1_677 p r)

private theorem ec41470_4531_1_681 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) ec41470_4531_1_24 ec41470_4531_1_270 → @Eq Real ec41470_4531_1_24 ec41470_4531_1_49 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_283 ec41470_4531_1_270) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_531 p r ec41470_4531_1_49 ec41470_4531_1_24 ec41470_4531_1_283 ec41470_4531_1_270 (ec41470_4531_1_670 p r)

private theorem ec41470_4531_1_682 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) ec41470_4531_1_64 ec41470_4531_1_218 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_4531_1_123 p) ec41470_4531_1_64) (Nat.add ec41470_4531_1_277 ec41470_4531_1_218) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_534 p r (ec41470_4531_1_123 p) ec41470_4531_1_64 ec41470_4531_1_277 ec41470_4531_1_218 (ec41470_4531_1_672 p r)

private theorem ec41470_4531_1_683 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) (ec41470_4531_1_144 p) ec41470_4531_1_266 → @Eq Real (ec41470_4531_1_144 p) (ec41470_4531_1_123 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_280 ec41470_4531_1_266) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_531 p r (ec41470_4531_1_123 p) (ec41470_4531_1_144 p) ec41470_4531_1_280 ec41470_4531_1_266 (ec41470_4531_1_673 p r)

private theorem ec41470_4531_1_684 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r)) ec41470_4531_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4531_1_208 ec41470_4531_1_94) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_526 p r ec41470_4531_1_94 ec41470_4531_1_22 (ec41470_4531_1_431 p) (ec41470_4531_1_671 p r)

private theorem ec41470_4531_1_685 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r) ec41470_4531_1_94 (ec41470_4531_1_431 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_528 p r ec41470_4531_1_94 ec41470_4531_1_22 (ec41470_4531_1_431 p) (ec41470_4531_1_671 p r)

private theorem ec41470_4531_1_686 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_4531_1_22) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4531_1_208 ec41470_4531_1_94) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_529 p r ec41470_4531_1_94 ec41470_4531_1_22 (ec41470_4531_1_431 p) (ec41470_4531_1_671 p r)

private theorem ec41470_4531_1_687 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.add ec41470_4531_1_297 ec41470_4531_1_265) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_668 p r (ec41470_4531_1_548 p)

private theorem ec41470_4531_1_688 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_4531_1_140 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec41470_4531_1_52 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_307 ec41470_4531_1_311) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_602 p r (ec41470_4531_1_526 p r ec41470_4531_1_173 (ec41470_4531_1_140 p) (ec41470_4531_1_513 p r) (ec41470_4531_1_565 p r))

private theorem ec41470_4531_1_689 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_307 ec41470_4531_1_311) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_688 p r (ec41470_4531_1_53 p ec41470_4531_1_26 ((by decide +kernel))).2.2.1

private theorem ec41470_4531_1_690 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.mul (Nat.succ (nat_lit 1599)) ec41470_4531_1_401) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_501 p r ec41470_4531_1_401 Bool.false (nat_lit 1599) (ec41470_4531_1_687 p r)

private theorem ec41470_4531_1_691 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_4531_1_22)) (Nat.mul (nat_lit 10) ec41470_4531_1_272) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_537 p r ec41470_4531_1_22 ec41470_4531_1_272 (nat_lit 10) (ec41470_4531_1_686 p r)

private theorem ec41470_4531_1_692 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r) ec41470_4531_1_92 (ec41470_4531_1_422 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_528 p r ec41470_4531_1_92 ec41470_4531_1_24 (ec41470_4531_1_422 p) (ec41470_4531_1_685 p r)

private theorem ec41470_4531_1_693 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r)) ec41470_4531_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4531_1_208 ec41470_4531_1_92) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_526 p r ec41470_4531_1_92 ec41470_4531_1_24 (ec41470_4531_1_422 p) (ec41470_4531_1_685 p r)

private theorem ec41470_4531_1_694 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_4531_1_24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4531_1_208 ec41470_4531_1_92) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_529 p r ec41470_4531_1_92 ec41470_4531_1_24 (ec41470_4531_1_422 p) (ec41470_4531_1_685 p r)

private theorem ec41470_4531_1_695 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.add ec41470_4531_1_253 ec41470_4531_1_298) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_678 p r (ec41470_4531_1_548 p)

private theorem ec41470_4531_1_696 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_4531_1_25 ec41470_4531_1_78 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.add ec41470_4531_1_339 ec41470_4531_1_185) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_617 p r (ec41470_4531_1_489 p r ec41470_4531_1_56 ec41470_4531_1_25 (ec41470_4531_1_294 p) (ec41470_4531_1_570 p r))

private theorem ec41470_4531_1_697 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.add ec41470_4531_1_339 ec41470_4531_1_185) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_696 p r ec41470_4531_1_86

private theorem ec41470_4531_1_698 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_4531_1_25 ec41470_4531_1_78 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.add ec41470_4531_1_338 ec41470_4531_1_179) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_618 p r (ec41470_4531_1_485 p r ec41470_4531_1_58 ec41470_4531_1_25 (ec41470_4531_1_295 p) (ec41470_4531_1_571 p r))

private theorem ec41470_4531_1_699 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.add ec41470_4531_1_338 ec41470_4531_1_179) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_698 p r ec41470_4531_1_86

private theorem ec41470_4531_1_700 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.mul (Nat.succ (nat_lit 799)) ec41470_4531_1_396) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_491 p r ec41470_4531_1_396 Bool.false (nat_lit 799) (ec41470_4531_1_695 p r)

private theorem ec41470_4531_1_701 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_4531_1_24) ec41470_4531_1_269 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_4531_1_45 ec41470_4531_1_24)) (Nat.add ec41470_4531_1_278 ec41470_4531_1_269) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec41470_4531_1_525 p r) ec41470_4531_1_45 ec41470_4531_1_24 ec41470_4531_1_278 ec41470_4531_1_269 (ec41470_4531_1_691 p r)

private theorem ec41470_4531_1_702 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.mul (Nat.succ (nat_lit 137438953471999999999)) ec41470_4531_1_417) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_536 p r ec41470_4531_1_417 Bool.false (nat_lit 137438953471999999999) (ec41470_4531_1_689 p r)

private theorem ec41470_4531_1_703 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.mul (Nat.succ (nat_lit 223999)) ec41470_4531_1_391) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_501 p r ec41470_4531_1_391 Bool.false (nat_lit 223999) (ec41470_4531_1_697 p r)

private theorem ec41470_4531_1_704 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.mul (Nat.succ (nat_lit 19199)) ec41470_4531_1_392) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_491 p r ec41470_4531_1_392 Bool.false (nat_lit 19199) (ec41470_4531_1_699 p r)

private theorem ec41470_4531_1_705 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r) ec41470_4531_1_83 (ec41470_4531_1_385 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_528 p r ec41470_4531_1_83 (ec41470_4531_1_144 p) (ec41470_4531_1_385 p) (ec41470_4531_1_692 p r)

private theorem ec41470_4531_1_706 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_4531_1_144 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4531_1_208 ec41470_4531_1_83) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_529 p r ec41470_4531_1_83 (ec41470_4531_1_144 p) (ec41470_4531_1_385 p) (ec41470_4531_1_692 p r)

private theorem ec41470_4531_1_707 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r)) (ec41470_4531_1_144 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4531_1_208 ec41470_4531_1_83) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_526 p r ec41470_4531_1_83 (ec41470_4531_1_144 p) (ec41470_4531_1_385 p) (ec41470_4531_1_692 p r)

private theorem ec41470_4531_1_708 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) ec41470_4531_1_376 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.add ec41470_4531_1_402 ec41470_4531_1_376) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_494 p r ec41470_4531_1_402 ec41470_4531_1_376 Bool.false Bool.true (ec41470_4531_1_700 p r)

private theorem ec41470_4531_1_709 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_4531_1_117) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4531_1_208 ec41470_4531_1_67) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_529 p r ec41470_4531_1_67 ec41470_4531_1_117 (ec41470_4531_1_336 p) (ec41470_4531_1_705 p r)

private theorem ec41470_4531_1_710 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r) ec41470_4531_1_67 (ec41470_4531_1_336 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_528 p r ec41470_4531_1_67 ec41470_4531_1_117 (ec41470_4531_1_336 p) (ec41470_4531_1_705 p r)

private theorem ec41470_4531_1_711 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r)) ec41470_4531_1_117 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4531_1_208 ec41470_4531_1_67) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_526 p r ec41470_4531_1_67 ec41470_4531_1_117 (ec41470_4531_1_336 p) (ec41470_4531_1_705 p r)

private theorem ec41470_4531_1_712 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) (ec41470_4531_1_23 p) ec41470_4531_1_287 → @LE.le Real Real.instLE (ec41470_4531_1_144 p) (ec41470_4531_1_23 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_263 ec41470_4531_1_287) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_533 p r (ec41470_4531_1_144 p) (ec41470_4531_1_23 p) ec41470_4531_1_263 ec41470_4531_1_287 (ec41470_4531_1_706 p r)

private theorem ec41470_4531_1_713 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) ec41470_4531_1_462 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_418 ec41470_4531_1_462) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_530 p r ec41470_4531_1_418 ec41470_4531_1_462 Bool.false Bool.false (ec41470_4531_1_702 p r)

private theorem ec41470_4531_1_714 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec41470_4531_1_117)) (Nat.mul (nat_lit 594) ec41470_4531_1_256) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_537 p r ec41470_4531_1_117 ec41470_4531_1_256 (nat_lit 594) (ec41470_4531_1_709 p r)

private theorem ec41470_4531_1_715 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec41470_4531_1_117) (Nat.mul (nat_lit 100) ec41470_4531_1_258) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_538 p r ec41470_4531_1_117 ec41470_4531_1_258 (nat_lit 100) (ec41470_4531_1_711 p r)

private theorem ec41470_4531_1_716 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_4531_1_119 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4531_1_208 ec41470_4531_1_62) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_529 p r ec41470_4531_1_62 (ec41470_4531_1_119 p) (ec41470_4531_1_260 p) (ec41470_4531_1_710 p r)

private theorem ec41470_4531_1_717 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r) ec41470_4531_1_62 (ec41470_4531_1_260 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_528 p r ec41470_4531_1_62 (ec41470_4531_1_119 p) (ec41470_4531_1_260 p) (ec41470_4531_1_710 p r)

private theorem ec41470_4531_1_718 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r)) (ec41470_4531_1_119 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4531_1_208 ec41470_4531_1_62) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_526 p r ec41470_4531_1_62 (ec41470_4531_1_119 p) (ec41470_4531_1_260 p) (ec41470_4531_1_710 p r)

private theorem ec41470_4531_1_719 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) ec41470_4531_1_22 ec41470_4531_1_273 → @Eq Real ec41470_4531_1_22 ec41470_4531_1_117 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_256 ec41470_4531_1_273) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_531 p r ec41470_4531_1_117 ec41470_4531_1_22 ec41470_4531_1_256 ec41470_4531_1_273 (ec41470_4531_1_709 p r)

private theorem ec41470_4531_1_720 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r)) ec41470_4531_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4531_1_208 ec41470_4531_1_27) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_526 p r ec41470_4531_1_27 ec41470_4531_1_25 (ec41470_4531_1_204 p) (ec41470_4531_1_717 p r)

private theorem ec41470_4531_1_721 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r) ec41470_4531_1_27 (ec41470_4531_1_204 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_528 p r ec41470_4531_1_27 ec41470_4531_1_25 (ec41470_4531_1_204 p) (ec41470_4531_1_717 p r)

private theorem ec41470_4531_1_722 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_4531_1_25) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4531_1_208 ec41470_4531_1_27) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_529 p r ec41470_4531_1_27 ec41470_4531_1_25 (ec41470_4531_1_204 p) (ec41470_4531_1_717 p r)

private theorem ec41470_4531_1_723 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) ec41470_4531_1_64 ec41470_4531_1_218 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_4531_1_119 p) ec41470_4531_1_64) (Nat.add ec41470_4531_1_250 ec41470_4531_1_218) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_534 p r (ec41470_4531_1_119 p) ec41470_4531_1_64 ec41470_4531_1_250 ec41470_4531_1_218 (ec41470_4531_1_718 p r)

private theorem ec41470_4531_1_724 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_4531_1_135 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 214) (ec41470_4531_1_52 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_299 ec41470_4531_1_308) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_608 p r (ec41470_4531_1_584 p r)

private theorem ec41470_4531_1_725 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) ec41470_4531_1_47 ec41470_4531_1_286 → @LE.le Real Real.instLE ec41470_4531_1_129 ec41470_4531_1_47 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_267 ec41470_4531_1_286) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_533 p r ec41470_4531_1_129 ec41470_4531_1_47 ec41470_4531_1_267 ec41470_4531_1_286 (ec41470_4531_1_714 p r)

private theorem ec41470_4531_1_726 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) (ec41470_4531_1_141 p) ec41470_4531_1_223 → @Eq Real (ec41470_4531_1_141 p) (ec41470_4531_1_119 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_242 ec41470_4531_1_223) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_531 p r (ec41470_4531_1_119 p) (ec41470_4531_1_141 p) ec41470_4531_1_242 ec41470_4531_1_223 (ec41470_4531_1_716 p r)

private theorem ec41470_4531_1_727 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_299 ec41470_4531_1_308) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_724 p r (ec41470_4531_1_98 p).2.1

private theorem ec41470_4531_1_728 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE ec41470_4531_1_192 (ec41470_4531_1_52 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_291 ec41470_4531_1_304) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_631 p r (ec41470_4531_1_582 p r)

private theorem ec41470_4531_1_729 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r) ec41470_4531_1_8 ec41470_4531_1_81 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_528 p r ec41470_4531_1_8 (ec41470_4531_1_141 p) ec41470_4531_1_81 (ec41470_4531_1_721 p r)

private theorem ec41470_4531_1_730 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_4531_1_141 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4531_1_208 ec41470_4531_1_8) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_529 p r ec41470_4531_1_8 (ec41470_4531_1_141 p) ec41470_4531_1_81 (ec41470_4531_1_721 p r)

private theorem ec41470_4531_1_731 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r)) (ec41470_4531_1_141 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4531_1_208 ec41470_4531_1_8) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_526 p r ec41470_4531_1_8 (ec41470_4531_1_141 p) ec41470_4531_1_81 (ec41470_4531_1_721 p r)

private theorem ec41470_4531_1_732 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) ec41470_4531_1_192 ec41470_4531_1_289 → @Eq Real ec41470_4531_1_192 ec41470_4531_1_25 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_237 ec41470_4531_1_289) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_531 p r ec41470_4531_1_25 ec41470_4531_1_192 ec41470_4531_1_237 ec41470_4531_1_289 (ec41470_4531_1_722 p r)

private theorem ec41470_4531_1_733 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.mul (Nat.succ (nat_lit 3199)) ec41470_4531_1_415) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_536 p r ec41470_4531_1_415 Bool.false (nat_lit 3199) (ec41470_4531_1_727 p r)

private theorem ec41470_4531_1_734 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (ec41470_4531_1_115 p) (ec41470_4531_1_41 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_284 ec41470_4531_1_305) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_664 p r (ec41470_4531_1_526 p r ec41470_4531_1_166 (ec41470_4531_1_41 p r) (ec41470_4531_1_512 p) (ec41470_4531_1_574 p r))

private theorem ec41470_4531_1_735 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_4531_1_48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4531_1_208 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_529 p r (nat_lit 1) ec41470_4531_1_48 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13213372422030150682522468)) (ec41470_4531_1_729 p r)

private theorem ec41470_4531_1_736 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r)) ec41470_4531_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4531_1_208 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_526 p r (nat_lit 1) ec41470_4531_1_48 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13213372422030150682522468)) (ec41470_4531_1_729 p r)

private theorem ec41470_4531_1_737 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) (ec41470_4531_1_55 p) ec41470_4531_1_332 → @LE.le Real Real.instLE (ec41470_4531_1_141 p) (ec41470_4531_1_55 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_225 ec41470_4531_1_332) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_533 p r (ec41470_4531_1_141 p) (ec41470_4531_1_55 p) ec41470_4531_1_225 ec41470_4531_1_332 (ec41470_4531_1_730 p r)

private theorem ec41470_4531_1_738 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_291 ec41470_4531_1_304) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_728 p r (ec41470_4531_1_546 p)

private theorem ec41470_4531_1_739 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec41470_4531_1_48)) (Nat.mul (nat_lit 69) ec41470_4531_1_215) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_537 p r ec41470_4531_1_48 ec41470_4531_1_215 (nat_lit 69) (ec41470_4531_1_735 p r)

private theorem ec41470_4531_1_740 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec41470_4531_1_48) (Nat.mul (nat_lit 1048576) ec41470_4531_1_212) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_538 p r ec41470_4531_1_48 ec41470_4531_1_212 (nat_lit 1048576) (ec41470_4531_1_736 p r)

private theorem ec41470_4531_1_741 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.add ec41470_4531_1_335 ec41470_4531_1_352) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_652 p r (ec41470_4531_1_596 p r)

private theorem ec41470_4531_1_742 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.add ec41470_4531_1_334 ec41470_4531_1_353) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_653 p r (ec41470_4531_1_598 p r)

private theorem ec41470_4531_1_743 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.mul (Nat.succ (nat_lit 41231686041599999315199)) ec41470_4531_1_412) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_536 p r ec41470_4531_1_412 Bool.false (nat_lit 41231686041599999315199) (ec41470_4531_1_738 p r)

private theorem ec41470_4531_1_744 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_4531_1_48 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add (nat_lit 0) ec41470_4531_1_212) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_535 p r OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_4531_1_48 (nat_lit 0) ec41470_4531_1_212 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_4531_1_525 p r)) (ec41470_4531_1_736 p r)

private theorem ec41470_4531_1_745 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add (nat_lit 0) ec41470_4531_1_212) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_744 p r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

private theorem ec41470_4531_1_746 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) ec41470_4531_1_450 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.add ec41470_4531_1_432 ec41470_4531_1_450) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_498 p r ec41470_4531_1_432 ec41470_4531_1_450 Bool.false Bool.false (ec41470_4531_1_741 p r)

private theorem ec41470_4531_1_747 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) ec41470_4531_1_127 ec41470_4531_1_264 → @LT.lt Real Real.instLT ec41470_4531_1_63 ec41470_4531_1_127 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_224 ec41470_4531_1_264) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_535 p r ec41470_4531_1_63 ec41470_4531_1_127 ec41470_4531_1_224 ec41470_4531_1_264 (ec41470_4531_1_739 p r)

private theorem ec41470_4531_1_748 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) ec41470_4531_1_439 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.add ec41470_4531_1_433 ec41470_4531_1_439) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_494 p r ec41470_4531_1_433 ec41470_4531_1_439 Bool.false Bool.true (ec41470_4531_1_742 p r)

private theorem ec41470_4531_1_749 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.mul (Nat.succ (nat_lit 942425346405092541108916)) ec41470_4531_1_226) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_536 p r ec41470_4531_1_226 Bool.true (nat_lit 942425346405092541108916) (ec41470_4531_1_745 p r)

private theorem ec41470_4531_1_750 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (ec41470_4531_1_141 p) (ec41470_4531_1_55 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_225 ec41470_4531_1_332) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_737 p r (ec41470_4531_1_526 p r ec41470_4531_1_197 (ec41470_4531_1_55 p) (ec41470_4531_1_523 p r) (ec41470_4531_1_527 p r))

private theorem ec41470_4531_1_751 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_225 ec41470_4531_1_332) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_750 p r (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec41470_4531_1_126 p) (ec41470_4531_1_29 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1 (ec41470_4531_1_132 p).1)

private theorem ec41470_4531_1_752 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.add ec41470_4531_1_344 ec41470_4531_1_314) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_629 p r (ec41470_4531_1_650 p r)

private theorem ec41470_4531_1_753 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.add ec41470_4531_1_340 ec41470_4531_1_313) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_630 p r (ec41470_4531_1_651 p r)

private theorem ec41470_4531_1_754 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.add ec41470_4531_1_175 ec41470_4531_1_301) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_498 p r ec41470_4531_1_175 ec41470_4531_1_301 Bool.true Bool.true (ec41470_4531_1_501 p r ec41470_4531_1_161 Bool.true (nat_lit 5141810) (ec41470_4531_1_496 p r OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_4531_1_48 (nat_lit 0) ec41470_4531_1_159 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_4531_1_486 p r)) (ec41470_4531_1_489 p r (nat_lit 1) ec41470_4531_1_48 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 72326844)) (ec41470_4531_1_579 p r)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (ec41470_4531_1_679 p r)

private theorem ec41470_4531_1_755 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.add ec41470_4531_1_176 ec41470_4531_1_300) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_494 p r ec41470_4531_1_176 ec41470_4531_1_300 Bool.true Bool.true (ec41470_4531_1_491 p r ec41470_4531_1_167 Bool.true (nat_lit 434906) (ec41470_4531_1_499 p r OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_4531_1_48 (nat_lit 0) ec41470_4531_1_155 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_4531_1_481 p r)) (ec41470_4531_1_485 p r (nat_lit 1) ec41470_4531_1_48 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6747228)) (ec41470_4531_1_580 p r)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (ec41470_4531_1_680 p r)

private theorem ec41470_4531_1_756 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.mul (Nat.succ (nat_lit 2097151999999999)) ec41470_4531_1_404) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_536 p r ec41470_4531_1_404 Bool.false (nat_lit 2097151999999999) (ec41470_4531_1_751 p r)

private theorem ec41470_4531_1_757 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) ec41470_4531_1_467 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_406 ec41470_4531_1_467) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_530 p r ec41470_4531_1_406 ec41470_4531_1_467 Bool.false Bool.true (ec41470_4531_1_756 p r)

private theorem ec41470_4531_1_758 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.add ec41470_4531_1_360 ec41470_4531_1_403) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_588 p r (ec41470_4531_1_690 p r)

private theorem ec41470_4531_1_759 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_4531_1_135 p) ec41470_4531_1_22) (Nat.add ec41470_4531_1_296 ec41470_4531_1_273) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_607 p r (ec41470_4531_1_684 p r)

private theorem ec41470_4531_1_760 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_4531_1_115 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec41470_4531_1_23 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_293 ec41470_4531_1_285) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_663 p r (ec41470_4531_1_658 p r)

private theorem ec41470_4531_1_761 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_293 ec41470_4531_1_285) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_760 p r (ec41470_4531_1_90 p).2.1

private theorem ec41470_4531_1_762 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.mul (Nat.succ (nat_lit 3199)) ec41470_4531_1_407) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_536 p r ec41470_4531_1_407 Bool.false (nat_lit 3199) (ec41470_4531_1_761 p r)

private theorem ec41470_4531_1_763 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) ec41470_4531_1_416 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_410 ec41470_4531_1_416) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_530 p r ec41470_4531_1_410 ec41470_4531_1_416 Bool.false Bool.false (ec41470_4531_1_762 p r)

private theorem ec41470_4531_1_764 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.add ec41470_4531_1_341 ec41470_4531_1_397) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_619 p r (ec41470_4531_1_703 p r)

private theorem ec41470_4531_1_765 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.add ec41470_4531_1_342 ec41470_4531_1_400) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_620 p r (ec41470_4531_1_704 p r)

private theorem ec41470_4531_1_766 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (ec41470_4531_1_144 p) (ec41470_4531_1_23 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_263 ec41470_4531_1_287) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_712 p r (ec41470_4531_1_637 p r)

private theorem ec41470_4531_1_767 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_263 ec41470_4531_1_287) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_766 p r (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec41470_4531_1_125 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec41470_4531_1_19 p) (ec41470_4531_1_134 p))

private theorem ec41470_4531_1_768 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_4531_1_251 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_4531_1_135 p) ec41470_4531_1_22) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_319 ec41470_4531_1_405) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_532 p r (ec41470_4531_1_251 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_4531_1_135 p) ec41470_4531_1_22) ec41470_4531_1_319 ec41470_4531_1_405 (ec41470_4531_1_529 p r ec41470_4531_1_187 (ec41470_4531_1_251 p) (ec41470_4531_1_518 p r) (ec41470_4531_1_551 p r)) (ec41470_4531_1_759 p r)

private theorem ec41470_4531_1_769 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.mul (Nat.succ (nat_lit 3199999)) ec41470_4531_1_394) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_536 p r ec41470_4531_1_394 Bool.false (nat_lit 3199999) (ec41470_4531_1_767 p r)

private theorem ec41470_4531_1_770 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_4531_1_192 ec41470_4531_1_25 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_237 ec41470_4531_1_289) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_732 p r (ec41470_4531_1_614 p r)

private theorem ec41470_4531_1_771 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_237 ec41470_4531_1_289) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_770 p r ec41470_4531_1_302

private theorem ec41470_4531_1_772 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_4531_1_24 ec41470_4531_1_49 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_283 ec41470_4531_1_270) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_681 p r (ec41470_4531_1_693 p r)

private theorem ec41470_4531_1_773 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_283 ec41470_4531_1_270) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_772 p r ec41470_4531_1_66

private theorem ec41470_4531_1_774 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) ec41470_4531_1_435 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_398 ec41470_4531_1_435) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_530 p r ec41470_4531_1_398 ec41470_4531_1_435 Bool.false Bool.true (ec41470_4531_1_769 p r)

private theorem ec41470_4531_1_775 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_319 ec41470_4531_1_405) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_768 p r ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_4531_1_240 p) (ec41470_4531_1_124 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec41470_4531_1_112 (ec41470_4531_1_124 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 2))) ((by decide +kernel))).1 ((ec41470_4531_1_98 p).1 (ec41470_4531_1_545 p)))

private theorem ec41470_4531_1_776 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.mul (Nat.succ (nat_lit 41231686041599999315199)) ec41470_4531_1_387) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_536 p r ec41470_4531_1_387 Bool.false (nat_lit 41231686041599999315199) (ec41470_4531_1_771 p r)

private theorem ec41470_4531_1_777 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.mul (Nat.succ (nat_lit 41231686041599999315199)) ec41470_4531_1_393) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_536 p r ec41470_4531_1_393 Bool.false (nat_lit 41231686041599999315199) (ec41470_4531_1_773 p r)

private theorem ec41470_4531_1_778 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_4531_1_144 p) (ec41470_4531_1_123 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_280 ec41470_4531_1_266) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_683 p r (ec41470_4531_1_707 p r)

private theorem ec41470_4531_1_779 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_280 ec41470_4531_1_266) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_778 p r (ec41470_4531_1_131 p).2

private theorem ec41470_4531_1_780 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.mul (Nat.succ (nat_lit 3199)) ec41470_4531_1_440) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_536 p r ec41470_4531_1_440 Bool.false (nat_lit 3199) (ec41470_4531_1_775 p r)

private theorem ec41470_4531_1_781 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) ec41470_4531_1_414 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_399 ec41470_4531_1_414) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_530 p r ec41470_4531_1_399 ec41470_4531_1_414 Bool.false Bool.false (ec41470_4531_1_777 p r)

private theorem ec41470_4531_1_782 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_4531_1_45 ec41470_4531_1_24)) (Nat.add ec41470_4531_1_278 ec41470_4531_1_269) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_701 p r (ec41470_4531_1_694 p r)

private theorem ec41470_4531_1_783 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.mul (Nat.succ (nat_lit 3199999)) ec41470_4531_1_382) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_536 p r ec41470_4531_1_382 Bool.false (nat_lit 3199999) (ec41470_4531_1_779 p r)

private theorem ec41470_4531_1_784 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) ec41470_4531_1_239 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_445 ec41470_4531_1_239) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_530 p r ec41470_4531_1_445 ec41470_4531_1_239 Bool.false Bool.true (ec41470_4531_1_780 p r)

private theorem ec41470_4531_1_785 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE ec41470_4531_1_129 ec41470_4531_1_47 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_267 ec41470_4531_1_286) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_725 p r (ec41470_4531_1_669 p r)

private theorem ec41470_4531_1_786 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_267 ec41470_4531_1_286) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_785 p r ec41470_4531_1_89

private theorem ec41470_4531_1_787 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) ec41470_4531_1_25 ec41470_4531_1_235 → @Eq Real ec41470_4531_1_25 ec41470_4531_1_78 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_386 ec41470_4531_1_235) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_531 p r ec41470_4531_1_78 ec41470_4531_1_25 ec41470_4531_1_386 ec41470_4531_1_235 (ec41470_4531_1_782 p r)

private theorem ec41470_4531_1_788 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_4531_1_22 ec41470_4531_1_117 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_256 ec41470_4531_1_273) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_719 p r (ec41470_4531_1_684 p r)

private theorem ec41470_4531_1_789 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_256 ec41470_4531_1_273) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_788 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec41470_4531_1_790 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.mul (Nat.succ (nat_lit 1610612735999999973249)) ec41470_4531_1_389) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_536 p r ec41470_4531_1_389 Bool.false (nat_lit 1610612735999999973249) (ec41470_4531_1_786 p r)

private theorem ec41470_4531_1_791 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.mul (Nat.succ (nat_lit 412316860415999993148799)) ec41470_4531_1_380) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_536 p r ec41470_4531_1_380 Bool.false (nat_lit 412316860415999993148799) (ec41470_4531_1_789 p r)

private theorem ec41470_4531_1_792 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.add ec41470_4531_1_447 ec41470_4531_1_424) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_646 p r (ec41470_4531_1_752 p r)

private theorem ec41470_4531_1_793 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.add ec41470_4531_1_448 ec41470_4531_1_426) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_647 p r (ec41470_4531_1_753 p r)

private theorem ec41470_4531_1_794 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) ec41470_4531_1_390 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_395 ec41470_4531_1_390) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_530 p r ec41470_4531_1_395 ec41470_4531_1_390 Bool.false Bool.false (ec41470_4531_1_790 p r)

private theorem ec41470_4531_1_795 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_4531_1_123 p) ec41470_4531_1_64) (Nat.add ec41470_4531_1_277 ec41470_4531_1_218) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_682 p r (ec41470_4531_1_740 p r)

private theorem ec41470_4531_1_796 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_4531_1_141 p) (ec41470_4531_1_119 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_242 ec41470_4531_1_223) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_726 p r (ec41470_4531_1_731 p r)

private theorem ec41470_4531_1_797 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_242 ec41470_4531_1_223) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_796 p r (ec41470_4531_1_132 p).2

private theorem ec41470_4531_1_798 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.add ec41470_4531_1_345 ec41470_4531_1_442) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_660 p r (ec41470_4531_1_764 p r)

private theorem ec41470_4531_1_799 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.add ec41470_4531_1_343 ec41470_4531_1_441) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_661 p r (ec41470_4531_1_765 p r)

private theorem ec41470_4531_1_800 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.mul (Nat.succ (nat_lit 2097151999999999)) ec41470_4531_1_356) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_536 p r ec41470_4531_1_356 Bool.false (nat_lit 2097151999999999) (ec41470_4531_1_797 p r)

private theorem ec41470_4531_1_801 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.add ec41470_4531_1_402 ec41470_4531_1_376) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_708 p r (ec41470_4531_1_755 p r)

private theorem ec41470_4531_1_802 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT ec41470_4531_1_63 ec41470_4531_1_127 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_224 ec41470_4531_1_264) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_747 p r (ec41470_4531_1_715 p r)

private theorem ec41470_4531_1_803 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_224 ec41470_4531_1_264) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_802 p r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1

private theorem ec41470_4531_1_804 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4531_1_525 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_4531_1_119 p) ec41470_4531_1_64) (Nat.add ec41470_4531_1_250 ec41470_4531_1_218) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_723 p r (ec41470_4531_1_740 p r)

private theorem ec41470_4531_1_805 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) ec41470_4531_1_479 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.add ec41470_4531_1_464 ec41470_4531_1_479) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_498 p r ec41470_4531_1_464 ec41470_4531_1_479 Bool.false Bool.false (ec41470_4531_1_798 p r)

private theorem ec41470_4531_1_806 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) ec41470_4531_1_475 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.add ec41470_4531_1_465 ec41470_4531_1_475) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_494 p r ec41470_4531_1_465 ec41470_4531_1_475 Bool.false Bool.true (ec41470_4531_1_799 p r)

private theorem ec41470_4531_1_807 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) ec41470_4531_1_388 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_362 ec41470_4531_1_388) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_530 p r ec41470_4531_1_362 ec41470_4531_1_388 Bool.false Bool.false (ec41470_4531_1_800 p r)

private theorem ec41470_4531_1_808 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) ec41470_4531_1_474 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.add ec41470_4531_1_451 ec41470_4531_1_474) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_494 p r ec41470_4531_1_451 ec41470_4531_1_474 Bool.true Bool.false (ec41470_4531_1_801 p r)

private theorem ec41470_4531_1_809 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.mul (Nat.succ (nat_lit 13690208255999999772592)) ec41470_4531_1_363) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_536 p r ec41470_4531_1_363 Bool.true (nat_lit 13690208255999999772592) (ec41470_4531_1_803 p r)

private theorem ec41470_4531_1_810 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) ec41470_4531_1_449 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_367 ec41470_4531_1_449) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_530 p r ec41470_4531_1_367 ec41470_4531_1_449 Bool.true Bool.false (ec41470_4531_1_809 p r)

private theorem ec41470_4531_1_811 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_4531_1_136 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_4531_1_123 p) ec41470_4531_1_64) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_322 ec41470_4531_1_374) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_535 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_4531_1_136 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_4531_1_123 p) ec41470_4531_1_64) ec41470_4531_1_322 ec41470_4531_1_374 (ec41470_4531_1_537 p r (ec41470_4531_1_136 p) ec41470_4531_1_316 (nat_lit 65536) (ec41470_4531_1_529 p r ec41470_4531_1_184 (ec41470_4531_1_136 p) (ec41470_4531_1_516 p r) (ec41470_4531_1_560 p r))) (ec41470_4531_1_795 p r)

private theorem ec41470_4531_1_812 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_322 ec41470_4531_1_374) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_811 p r ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec41470_4531_1_123 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec41470_4531_1_29 p) ec41470_4531_1_31 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 5000))).1)

private theorem ec41470_4531_1_813 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.mul (Nat.succ (nat_lit 3199999)) ec41470_4531_1_436) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_536 p r ec41470_4531_1_436 Bool.true (nat_lit 3199999) (ec41470_4531_1_812 p r)

private theorem ec41470_4531_1_814 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_428 ec41470_4531_1_381) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_613 p r (ec41470_4531_1_791 p r)

private theorem ec41470_4531_1_815 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) ec41470_4531_1_466 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_437 ec41470_4531_1_466) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_530 p r ec41470_4531_1_437 ec41470_4531_1_466 Bool.true Bool.true (ec41470_4531_1_813 p r)

private theorem ec41470_4531_1_816 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.add ec41470_4531_1_432 ec41470_4531_1_450) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_746 p r (ec41470_4531_1_758 p r)

private theorem ec41470_4531_1_817 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_410 ec41470_4531_1_416) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_763 p r (ec41470_4531_1_733 p r)

private theorem ec41470_4531_1_818 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_4531_1_140 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_4531_1_119 p) ec41470_4531_1_64) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_315 ec41470_4531_1_357) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_535 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_4531_1_140 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_4531_1_119 p) ec41470_4531_1_64) ec41470_4531_1_315 ec41470_4531_1_357 (ec41470_4531_1_537 p r (ec41470_4531_1_140 p) ec41470_4531_1_312 (nat_lit 65536) (ec41470_4531_1_529 p r ec41470_4531_1_173 (ec41470_4531_1_140 p) (ec41470_4531_1_513 p r) (ec41470_4531_1_565 p r))) (ec41470_4531_1_804 p r)

private theorem ec41470_4531_1_819 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_315 ec41470_4531_1_357) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_818 p r ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec41470_4531_1_119 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec41470_4531_1_33 p) ec41470_4531_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 150))).1)

private theorem ec41470_4531_1_820 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) ec41470_4531_1_507 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_463 ec41470_4531_1_507) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_530 p r ec41470_4531_1_463 ec41470_4531_1_507 Bool.false Bool.false (ec41470_4531_1_817 p r)

private theorem ec41470_4531_1_821 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.mul (Nat.succ (nat_lit 2097151999999999)) ec41470_4531_1_434) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_536 p r ec41470_4531_1_434 Bool.true (nat_lit 2097151999999999) (ec41470_4531_1_819 p r)

private theorem ec41470_4531_1_822 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_4531_1_25 ec41470_4531_1_78 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_386 ec41470_4531_1_235) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_787 p r (ec41470_4531_1_720 p r)

private theorem ec41470_4531_1_823 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_386 ec41470_4531_1_235) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_822 p r ec41470_4531_1_86

private theorem ec41470_4531_1_824 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.mul (Nat.succ (nat_lit 41231686041599999315199)) ec41470_4531_1_427) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_536 p r ec41470_4531_1_427 Bool.false (nat_lit 41231686041599999315199) (ec41470_4531_1_823 p r)

private theorem ec41470_4531_1_825 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_399 ec41470_4531_1_414) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_781 p r (ec41470_4531_1_743 p r)

private theorem ec41470_4531_1_826 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) ec41470_4531_1_459 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_429 ec41470_4531_1_459) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_530 p r ec41470_4531_1_429 ec41470_4531_1_459 Bool.false Bool.false (ec41470_4531_1_824 p r)

private theorem ec41470_4531_1_827 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_445 ec41470_4531_1_239) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_784 p r (ec41470_4531_1_749 p r)

private theorem ec41470_4531_1_828 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) ec41470_4531_1_470 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_457 ec41470_4531_1_470) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_530 p r ec41470_4531_1_457 ec41470_4531_1_470 Bool.true Bool.true (ec41470_4531_1_827 p r)

private theorem ec41470_4531_1_829 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_418 ec41470_4531_1_462) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_713 p r (ec41470_4531_1_814 p r)

private theorem ec41470_4531_1_830 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_395 ec41470_4531_1_390) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_794 p r (ec41470_4531_1_776 p r)

private theorem ec41470_4531_1_831 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) ec41470_4531_1_508 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_455 ec41470_4531_1_508) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_530 p r ec41470_4531_1_455 ec41470_4531_1_508 Bool.false Bool.false (ec41470_4531_1_830 p r)

private theorem ec41470_4531_1_832 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_362 ec41470_4531_1_388) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_807 p r (ec41470_4531_1_783 p r)

private theorem ec41470_4531_1_833 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.add ec41470_4531_1_451 ec41470_4531_1_474) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_808 p r (ec41470_4531_1_793 p r)

private theorem ec41470_4531_1_834 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) ec41470_4531_1_519 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_481 p r) (Nat.add ec41470_4531_1_517 ec41470_4531_1_519) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_494 p r ec41470_4531_1_517 ec41470_4531_1_519 Bool.true Bool.true (ec41470_4531_1_833 p r)

private theorem ec41470_4531_1_835 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_398 ec41470_4531_1_435) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_774 p r (ec41470_4531_1_821 p r)

private theorem ec41470_4531_1_836 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.add ec41470_4531_1_464 ec41470_4531_1_479) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_805 p r (ec41470_4531_1_816 p r)

private theorem ec41470_4531_1_837 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_406 ec41470_4531_1_467) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_757 p r (ec41470_4531_1_835 p r)

private theorem ec41470_4531_1_838 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) ec41470_4531_1_511 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_506 ec41470_4531_1_511) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_530 p r ec41470_4531_1_506 ec41470_4531_1_511 Bool.true Bool.true (ec41470_4531_1_837 p r)

private theorem ec41470_4531_1_839 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_429 ec41470_4531_1_459) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_826 p r (ec41470_4531_1_825 p r)

private theorem ec41470_4531_1_840 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_463 ec41470_4531_1_507) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_820 p r (ec41470_4531_1_829 p r)

private theorem ec41470_4531_1_841 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_367 ec41470_4531_1_449) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_810 p r (ec41470_4531_1_832 p r)

private theorem ec41470_4531_1_844 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), Not (ec41470_4531_1_13 (ec41470_4531_1_1 p r) (ec41470_4531_1_122 p)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (h : Not (ec41470_4531_1_13 (ec41470_4531_1_1 p r) (ec41470_4531_1_122 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 6747228) ec41470_4531_1_147 (ec41470_4531_1_476 p r) (Nat.add ec41470_4531_1_517 ec41470_4531_1_519) (ec41470_4531_1_834 p r (ec41470_4531_1_806 p r (ec41470_4531_1_748 p r (ec41470_4531_1_591 p r (ec41470_4531_1_491 p r ec41470_4531_1_368 Bool.true (nat_lit 799) (ec41470_4531_1_499 p r (ec41470_4531_1_139 p) (ec41470_4531_1_843 p r) ec41470_4531_1_261 ec41470_4531_1_241 (ec41470_4531_1_480 p r ec41470_4531_1_142 (ec41470_4531_1_139 p) (ec41470_4531_1_472 p r) (ec41470_4531_1_488 p r)) (ec41470_4531_1_485 p r ec41470_4531_1_118 (ec41470_4531_1_843 p r) (ec41470_4531_1_454 p) (ec41470_4531_1_550 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec41470_4531_1_122 p) (ec41470_4531_1_842 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec41470_4531_1_842 p r) (ec41470_4531_1_122 p) h) ((ec41470_4531_1_97 p).1 (ec41470_4531_1_545 p))))))))) ((by decide +kernel))

private theorem ec41470_4531_1_845 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), ec41470_4531_1_13 (ec41470_4531_1_1 p r) (ec41470_4531_1_122 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @Classical.byContradiction (ec41470_4531_1_13 (ec41470_4531_1_1 p r) (ec41470_4531_1_122 p)) (ec41470_4531_1_844 p r)

private theorem ec41470_4531_1_846 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), ec41470_4531_1_13 (ec41470_4531_1_17 p r) (ec41470_4531_1_110 p) → And (ec41470_4531_1_13 (ec41470_4531_1_1 p r) (ec41470_4531_1_122 p)) (ec41470_4531_1_13 (ec41470_4531_1_17 p r) (ec41470_4531_1_110 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @And.intro (ec41470_4531_1_13 (ec41470_4531_1_1 p r) (ec41470_4531_1_122 p)) (ec41470_4531_1_13 (ec41470_4531_1_17 p r) (ec41470_4531_1_110 p)) (ec41470_4531_1_845 p r)

private theorem ec41470_4531_1_849 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_486 p r) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_498 p r

private theorem ec41470_4531_1_850 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), Not (ec41470_4531_1_13 (ec41470_4531_1_121 p) (ec41470_4531_1_1 p r)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (h : Not (ec41470_4531_1_13 (ec41470_4531_1_121 p) (ec41470_4531_1_1 p r))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 72326844) ec41470_4531_1_146 (ec41470_4531_1_477 p r) (Nat.add ec41470_4531_1_515 ec41470_4531_1_521) (ec41470_4531_1_849 p r ec41470_4531_1_515 ec41470_4531_1_521 Bool.true Bool.false (ec41470_4531_1_849 p r ec41470_4531_1_444 ec41470_4531_1_473 Bool.true Bool.false (ec41470_4531_1_849 p r ec41470_4531_1_373 ec41470_4531_1_375 Bool.true Bool.true (ec41470_4531_1_501 p r ec41470_4531_1_364 Bool.true (nat_lit 1599) (ec41470_4531_1_496 p r (ec41470_4531_1_848 p r) (ec41470_4531_1_137 p) ec41470_4531_1_248 ec41470_4531_1_255 (ec41470_4531_1_482 p r ec41470_4531_1_116 (ec41470_4531_1_848 p r) (ec41470_4531_1_453 p) (ec41470_4531_1_549 p r)) (ec41470_4531_1_489 p r ec41470_4531_1_133 (ec41470_4531_1_137 p) (ec41470_4531_1_461 p r) (ec41470_4531_1_541 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec41470_4531_1_847 p r) (ec41470_4531_1_121 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec41470_4531_1_121 p) (ec41470_4531_1_847 p r) h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_4531_1_238 p) (ec41470_4531_1_847 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 2052) ec41470_4531_1_32 (ec41470_4531_1_323 p) (Nat.add ec41470_4531_1_87 ec41470_4531_1_107) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_4531_1_238 p) (nat_lit 0) (ec41470_4531_1_44 ec41470_4531_1_0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec41470_4531_1_351 p)) (ec41470_4531_1_346 p ec41470_4531_1_0 (ec41470_4531_1_238 p) (ec41470_4531_1_148 p) (ec41470_4531_1_348 p)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_4531_1_351 p) ec41470_4531_1_87 ec41470_4531_1_107 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_4531_1_351 p) ec41470_4531_1_69 Bool.true (nat_lit 511) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_4531_1_351 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_4531_1_120 p) (nat_lit 0) ec41470_4531_1_57 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_4531_1_351 p)) (ec41470_4531_1_349 p (nat_lit 1) (ec41470_4531_1_120 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2052)) (ec41470_4531_1_456 p)) (ec41470_4531_1_547 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_4531_1_351 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) (ec41470_4531_1_120 p)) (ec41470_4531_1_238 p) ec41470_4531_1_70 ec41470_4531_1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_4531_1_351 p) (ec41470_4531_1_120 p) ec41470_4531_1_61 (nat_lit 512) (ec41470_4531_1_346 p (nat_lit 1) (ec41470_4531_1_120 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2052)) (ec41470_4531_1_456 p))) (ec41470_4531_1_349 p ec41470_4531_1_0 (ec41470_4531_1_238 p) (ec41470_4531_1_148 p) (ec41470_4531_1_348 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec41470_4531_1_238 p) (ec41470_4531_1_120 p) Bool.false (nat_lit 512) (nat_lit 0) (ec41470_4531_1_231 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_4531_1_847 p r) (ec41470_4531_1_238 p) (ec41470_4531_1_18 p r)))))) (ec41470_4531_1_754 p r)) (ec41470_4531_1_792 p r)) (ec41470_4531_1_836 p r)) ((by decide +kernel))

private theorem ec41470_4531_1_851 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), ec41470_4531_1_13 (ec41470_4531_1_121 p) (ec41470_4531_1_1 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @Classical.byContradiction (ec41470_4531_1_13 (ec41470_4531_1_121 p) (ec41470_4531_1_1 p r)) (ec41470_4531_1_850 p r)

private theorem ec41470_4531_1_852 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (ec41470_4531_1_13 (ec41470_4531_1_1 p r) (ec41470_4531_1_122 p)) (ec41470_4531_1_13 (ec41470_4531_1_17 p r) (ec41470_4531_1_110 p)) → And (ec41470_4531_1_13 (ec41470_4531_1_121 p) (ec41470_4531_1_1 p r)) (And (ec41470_4531_1_13 (ec41470_4531_1_1 p r) (ec41470_4531_1_122 p)) (ec41470_4531_1_13 (ec41470_4531_1_17 p r) (ec41470_4531_1_110 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @And.intro (ec41470_4531_1_13 (ec41470_4531_1_121 p) (ec41470_4531_1_1 p r)) (And (ec41470_4531_1_13 (ec41470_4531_1_1 p r) (ec41470_4531_1_122 p)) (ec41470_4531_1_13 (ec41470_4531_1_17 p r) (ec41470_4531_1_110 p))) (ec41470_4531_1_851 p r)

private theorem ec41470_4531_1_853 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_457 ec41470_4531_1_470) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_828 p r (ec41470_4531_1_841 p r)

private theorem ec41470_4531_1_854 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) ec41470_4531_1_522 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_514 ec41470_4531_1_522) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_530 p r ec41470_4531_1_514 ec41470_4531_1_522 Bool.true Bool.false (ec41470_4531_1_853 p r)

private theorem ec41470_4531_1_855 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_455 ec41470_4531_1_508) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_831 p r (ec41470_4531_1_839 p r)

private theorem ec41470_4531_1_856 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) ec41470_4531_1_539 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_520 ec41470_4531_1_539) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_530 p r ec41470_4531_1_520 ec41470_4531_1_539 Bool.false Bool.true (ec41470_4531_1_855 p r)

private theorem ec41470_4531_1_857 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_514 ec41470_4531_1_522) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_854 p r (ec41470_4531_1_840 p r)

private theorem ec41470_4531_1_858 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) ec41470_4531_1_544 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.add ec41470_4531_1_542 ec41470_4531_1_544) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_530 p r ec41470_4531_1_542 ec41470_4531_1_544 Bool.true Bool.true (ec41470_4531_1_857 p r)

private theorem ec41470_4531_1_859 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4531_1_525 p r) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_536 p r

private theorem ec41470_4531_1_861 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), Not (ec41470_4531_1_13 (ec41470_4531_1_17 p r) (ec41470_4531_1_110 p)) → @LT.lt Real Real.instLT (ec41470_4531_1_110 p) (ec41470_4531_1_860 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (h : Not (ec41470_4531_1_13 (ec41470_4531_1_17 p r) (ec41470_4531_1_110 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec41470_4531_1_860 p r) (ec41470_4531_1_110 p) h

private theorem ec41470_4531_1_862 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), Not (ec41470_4531_1_13 (ec41470_4531_1_17 p r) (ec41470_4531_1_110 p)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (h : Not (ec41470_4531_1_13 (ec41470_4531_1_17 p r) (ec41470_4531_1_110 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 13213372422030150682522468) ec41470_4531_1_208 (ec41470_4531_1_524 p r) (Nat.add ec41470_4531_1_542 ec41470_4531_1_544) (ec41470_4531_1_858 p r (ec41470_4531_1_856 p r (ec41470_4531_1_838 p r (ec41470_4531_1_815 p r (ec41470_4531_1_530 p r ec41470_4531_1_423 ec41470_4531_1_413 Bool.false Bool.true (ec41470_4531_1_859 p r ec41470_4531_1_420 Bool.false (nat_lit 3199) (ec41470_4531_1_643 p r (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec41470_4531_1_860 p r) (ec41470_4531_1_240 p) (ec41470_4531_1_9 p r).2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_4531_1_110 p) (ec41470_4531_1_860 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_4531_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 500))).1 (ec41470_4531_1_861 p r h))))) (ec41470_4531_1_859 p r ec41470_4531_1_411 Bool.true (nat_lit 3199) (ec41470_4531_1_734 p r (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec41470_4531_1_110 p) (ec41470_4531_1_860 p r) (ec41470_4531_1_861 p r h) ((ec41470_4531_1_90 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_4531_1_125 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec41470_4531_1_134 p) (ec41470_4531_1_19 p))))))))))) ((by decide +kernel))

private theorem ec41470_4531_1_863 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), ec41470_4531_1_13 (ec41470_4531_1_17 p r) (ec41470_4531_1_110 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @Classical.byContradiction (ec41470_4531_1_13 (ec41470_4531_1_17 p r) (ec41470_4531_1_110 p)) (ec41470_4531_1_862 p r)

private theorem ec41470_4531_1_864 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (ec41470_4531_1_13 (ec41470_4531_1_1 p r) (ec41470_4531_1_122 p)) (ec41470_4531_1_13 (ec41470_4531_1_17 p r) (ec41470_4531_1_110 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4531_1_846 p r (ec41470_4531_1_863 p r)

private theorem ec41470_4617_1_16 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r)) (And (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214)))))) (And (@LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r)) (And (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (@OAI.NumberTheory.ABC.Effective.Fold.Plan.bounds p r).2

private theorem ec41470_4617_1_20 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (ec41470_4617_1_16 p r).1

private theorem ec41470_4617_1_54 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_4617_1_26 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4617_1_26 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_4617_1_26 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4617_1_26 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4617_1_26 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_4617_1_26 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_4617_1_26 p) → @LE.le Real Real.instLE (ec41470_4617_1_26 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4617_1_26 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec41470_4617_1_26 p)

private theorem ec41470_4617_1_63 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel))

private theorem ec41470_4617_1_86 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel))

private theorem ec41470_4617_1_89 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec41470_4617_1_97 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_4617_1_26 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4617_1_26 p) ec41470_4617_1_30)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4617_1_26 p) ec41470_4617_1_30)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_4617_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_4617_1_26 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_4617_1_26 p) → @LE.le Real Real.instLE (ec41470_4617_1_26 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4617_1_26 p) ec41470_4617_1_30) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_4617_1_54 p ec41470_4617_1_30 ((by decide +kernel))).2

private theorem ec41470_4617_1_98 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4617_1_26 p) ec41470_4617_1_30)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_4617_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_4617_1_26 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_4617_1_97 p).2.1

private theorem ec41470_4617_1_156 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec41470_4617_1_107 ec41470_4617_1_29) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec41470_4617_1_29) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec41470_4617_1_29) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec41470_4617_1_107 ec41470_4617_1_29 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec41470_4617_1_255 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_4617_1_34 ec41470_4617_1_243 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_4617_1_34 ec41470_4617_1_243) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4617_1_34 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec41470_4617_1_34 ec41470_4617_1_243

private theorem ec41470_4617_1_260 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_4617_1_34 ec41470_4617_1_243 ec41470_4617_1_34 ec41470_4617_1_243 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec41470_4617_1_34 ec41470_4617_1_243

private theorem ec41470_4617_1_263 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_4617_1_34 ec41470_4617_1_243 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_4617_1_34 ec41470_4617_1_243) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4617_1_34 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec41470_4617_1_34 ec41470_4617_1_243

private theorem ec41470_4617_1_295 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_4617_1_184) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec41470_4617_1_184 Bool.false (nat_lit 10000000000) (nat_lit 1) ec41470_4617_1_156

private theorem ec41470_4617_1_402 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_4617_1_34 ec41470_4617_1_243 ec41470_4617_1_3 ec41470_4617_1_80 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec41470_4617_1_34 ec41470_4617_1_243 ec41470_4617_1_3 ec41470_4617_1_184 ec41470_4617_1_80 ec41470_4617_1_260

private theorem ec41470_4617_1_441 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6511052) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6511052) ec41470_4617_1_123 (ec41470_4617_1_437 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6511052) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6511052) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6511052) ec41470_4617_1_123 (ec41470_4617_1_437 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4617_1_123 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 6511052) ec41470_4617_1_123 (ec41470_4617_1_437 p r)

private theorem ec41470_4617_1_442 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6511052) ec41470_4617_1_123 (ec41470_4617_1_437 p r) ec41470_4617_1_123 (ec41470_4617_1_437 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 6511052) ec41470_4617_1_123 (ec41470_4617_1_437 p r)

private theorem ec41470_4617_1_443 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6511052) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6511052) ec41470_4617_1_123 (ec41470_4617_1_437 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6511052) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6511052) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6511052) ec41470_4617_1_123 (ec41470_4617_1_437 p r) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 6511052) ec41470_4617_1_123 (ec41470_4617_1_437 p r)

private theorem ec41470_4617_1_445 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6511052) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6511052) ec41470_4617_1_123 (ec41470_4617_1_437 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6511052) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6511052) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6511052) ec41470_4617_1_123 (ec41470_4617_1_437 p r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4617_1_123 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 6511052) ec41470_4617_1_123 (ec41470_4617_1_437 p r)

private theorem ec41470_4617_1_446 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4617_1_444 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4617_1_444 p r) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_4617_1_444 p r)

private theorem ec41470_4617_1_447 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4617_1_444 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4617_1_444 p r) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4617_1_444 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_4617_1_444 p r)

private theorem ec41470_4617_1_448 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4617_1_444 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4617_1_444 p r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4617_1_444 p r) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_4617_1_444 p r)

private theorem ec41470_4617_1_449 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4617_1_444 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4617_1_444 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_4617_1_444 p r)

private theorem ec41470_4617_1_450 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4617_1_444 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4617_1_444 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_4617_1_444 p r)

private theorem ec41470_4617_1_451 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4617_1_444 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4617_1_444 p r) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4617_1_444 p r) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_4617_1_444 p r)

private theorem ec41470_4617_1_452 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4617_1_444 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4617_1_444 p r) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4617_1_444 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_4617_1_444 p r)

private theorem ec41470_4617_1_506 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6511052) ec41470_4617_1_123 (ec41470_4617_1_437 p r) ec41470_4617_1_113 (ec41470_4617_1_431 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4617_1_443 p r ec41470_4617_1_113 (ec41470_4617_1_38 p r) (ec41470_4617_1_431 p) (ec41470_4617_1_442 p r)

private theorem ec41470_4617_1_509 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6511052) ec41470_4617_1_123 (ec41470_4617_1_437 p r) ec41470_4617_1_104 (ec41470_4617_1_420 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4617_1_443 p r ec41470_4617_1_104 (ec41470_4617_1_134 p) (ec41470_4617_1_420 p) (ec41470_4617_1_506 p r)

private theorem ec41470_4617_1_511 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_4617_1_184 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec41470_4617_1_34 ec41470_4617_1_243 (Nat.add ec41470_4617_1_87 ec41470_4617_1_106) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_4617_1_184 (nat_lit 0) (ec41470_4617_1_49 ec41470_4617_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec41470_4617_1_256) (ec41470_4617_1_255 ec41470_4617_1_3 ec41470_4617_1_184 ec41470_4617_1_80 ec41470_4617_1_260) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_4617_1_256 ec41470_4617_1_87 ec41470_4617_1_106 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_4617_1_256 ec41470_4617_1_70 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_4617_1_256 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_4617_1_43 (nat_lit 0) ec41470_4617_1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec41470_4617_1_256) (ec41470_4617_1_263 (nat_lit 1) ec41470_4617_1_43 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_4617_1_402) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_4617_1_256 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec41470_4617_1_43) ec41470_4617_1_184 ec41470_4617_1_67 ec41470_4617_1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_4617_1_256 ec41470_4617_1_43 ec41470_4617_1_57 (nat_lit 10000000000) (ec41470_4617_1_255 (nat_lit 1) ec41470_4617_1_43 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_4617_1_402)) (ec41470_4617_1_263 ec41470_4617_1_3 ec41470_4617_1_184 ec41470_4617_1_80 ec41470_4617_1_260) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec41470_4617_1_184 ec41470_4617_1_43 Bool.false (nat_lit 10000000000) (nat_lit 0) ec41470_4617_1_156)))

private theorem ec41470_4617_1_512 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_4617_1_26 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_4617_1_184 (ec41470_4617_1_26 p) ec41470_4617_1_511 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1

private theorem ec41470_4617_1_513 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_4617_1_184) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_4617_1_26 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec41470_4617_1_184 (ec41470_4617_1_26 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 ec41470_4617_1_511

private theorem ec41470_4617_1_514 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4617_1_26 p) ec41470_4617_1_30) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_4617_1_97 p).1 (ec41470_4617_1_512 p)

private theorem ec41470_4617_1_516 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6511052) ec41470_4617_1_123 (ec41470_4617_1_437 p r) ec41470_4617_1_99 (ec41470_4617_1_412 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4617_1_443 p r ec41470_4617_1_99 ec41470_4617_1_21 (ec41470_4617_1_412 p) (ec41470_4617_1_509 p r)

private theorem ec41470_4617_1_519 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6511052) ec41470_4617_1_123 (ec41470_4617_1_437 p r) ec41470_4617_1_93 (ec41470_4617_1_403 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4617_1_443 p r ec41470_4617_1_93 ec41470_4617_1_17 (ec41470_4617_1_403 p) (ec41470_4617_1_516 p r)

private theorem ec41470_4617_1_520 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6511052) ec41470_4617_1_123 (ec41470_4617_1_437 p r) ec41470_4617_1_92 (ec41470_4617_1_389 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4617_1_443 p r ec41470_4617_1_92 ec41470_4617_1_23 (ec41470_4617_1_389 p) (ec41470_4617_1_519 p r)

private theorem ec41470_4617_1_522 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6511052) ec41470_4617_1_123 (ec41470_4617_1_437 p r) ec41470_4617_1_78 (ec41470_4617_1_378 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4617_1_443 p r ec41470_4617_1_78 ec41470_4617_1_19 (ec41470_4617_1_378 p) (ec41470_4617_1_520 p r)

private theorem ec41470_4617_1_525 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6511052) ec41470_4617_1_123 (ec41470_4617_1_437 p r) ec41470_4617_1_66 (ec41470_4617_1_346 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4617_1_443 p r ec41470_4617_1_66 ec41470_4617_1_116 (ec41470_4617_1_346 p) (ec41470_4617_1_522 p r)

private theorem ec41470_4617_1_526 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6511052) ec41470_4617_1_123 (ec41470_4617_1_437 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_4617_1_116) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4617_1_123 ec41470_4617_1_66) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4617_1_441 p r ec41470_4617_1_66 ec41470_4617_1_116 (ec41470_4617_1_346 p) (ec41470_4617_1_522 p r)

private theorem ec41470_4617_1_529 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6511052) ec41470_4617_1_123 (ec41470_4617_1_437 p r)) (ec41470_4617_1_58 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4617_1_123 ec41470_4617_1_61) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4617_1_445 p r ec41470_4617_1_61 (ec41470_4617_1_58 p) (ec41470_4617_1_330 p) (ec41470_4617_1_525 p r)

private theorem ec41470_4617_1_530 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6511052) ec41470_4617_1_123 (ec41470_4617_1_437 p r) ec41470_4617_1_61 (ec41470_4617_1_330 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4617_1_443 p r ec41470_4617_1_61 (ec41470_4617_1_58 p) (ec41470_4617_1_330 p) (ec41470_4617_1_525 p r)

private theorem ec41470_4617_1_531 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6511052) ec41470_4617_1_123 (ec41470_4617_1_437 p r) ec41470_4617_1_40 ec41470_4617_1_248 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4617_1_443 p r ec41470_4617_1_40 (ec41470_4617_1_130 p) ec41470_4617_1_248 (ec41470_4617_1_530 p r)

private theorem ec41470_4617_1_533 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6511052) ec41470_4617_1_123 (ec41470_4617_1_437 p r) ec41470_4617_1_10 ec41470_4617_1_79 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4617_1_443 p r ec41470_4617_1_10 ec41470_4617_1_192 ec41470_4617_1_79 (ec41470_4617_1_531 p r)

private theorem ec41470_4617_1_544 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_4617_1_19 ec41470_4617_1_82 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4617_1_444 p r) (Nat.add ec41470_4617_1_316 ec41470_4617_1_180) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4617_1_452 p r ec41470_4617_1_82 ec41470_4617_1_19 ec41470_4617_1_316 ec41470_4617_1_180 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec41470_4617_1_444 p r) ec41470_4617_1_51 ec41470_4617_1_23 ec41470_4617_1_201 ec41470_4617_1_190 (ec41470_4617_1_450 p r ec41470_4617_1_17 ec41470_4617_1_197 (nat_lit 10) (ec41470_4617_1_441 p r ec41470_4617_1_93 ec41470_4617_1_17 (ec41470_4617_1_403 p) (ec41470_4617_1_516 p r))) (ec41470_4617_1_441 p r ec41470_4617_1_92 ec41470_4617_1_23 (ec41470_4617_1_389 p) (ec41470_4617_1_519 p r))) (ec41470_4617_1_445 p r ec41470_4617_1_78 ec41470_4617_1_19 (ec41470_4617_1_378 p) (ec41470_4617_1_520 p r))

private theorem ec41470_4617_1_545 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4617_1_444 p r) (Nat.add ec41470_4617_1_316 ec41470_4617_1_180) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4617_1_544 p r ec41470_4617_1_86

private theorem ec41470_4617_1_546 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4617_1_444 p r) (Nat.mul (Nat.succ (nat_lit 127)) ec41470_4617_1_269) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4617_1_446 p r ec41470_4617_1_269 Bool.false (nat_lit 127) (ec41470_4617_1_452 p r (ec41470_4617_1_71 p) (ec41470_4617_1_130 p) ec41470_4617_1_173 ec41470_4617_1_157 (ec41470_4617_1_450 p r (ec41470_4617_1_58 p) ec41470_4617_1_164 (nat_lit 214) (ec41470_4617_1_441 p r ec41470_4617_1_61 (ec41470_4617_1_58 p) (ec41470_4617_1_330 p) (ec41470_4617_1_525 p r))) (ec41470_4617_1_445 p r ec41470_4617_1_40 (ec41470_4617_1_130 p) ec41470_4617_1_248 (ec41470_4617_1_530 p r)) (ec41470_4617_1_98 p))

private theorem ec41470_4617_1_550 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT ec41470_4617_1_65 ec41470_4617_1_126 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4617_1_444 p r) (Nat.add ec41470_4617_1_144 ec41470_4617_1_175) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4617_1_451 p r ec41470_4617_1_65 ec41470_4617_1_126 ec41470_4617_1_144 ec41470_4617_1_175 (ec41470_4617_1_450 p r ec41470_4617_1_43 ec41470_4617_1_136 (nat_lit 69) (ec41470_4617_1_441 p r (nat_lit 1) ec41470_4617_1_43 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6511052)) (ec41470_4617_1_533 p r))) (ec41470_4617_1_449 p r ec41470_4617_1_116 ec41470_4617_1_171 (nat_lit 100) (ec41470_4617_1_445 p r ec41470_4617_1_66 ec41470_4617_1_116 (ec41470_4617_1_346 p) (ec41470_4617_1_522 p r)))

private theorem ec41470_4617_1_551 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4617_1_444 p r) (Nat.add ec41470_4617_1_144 ec41470_4617_1_175) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4617_1_550 p r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1

private theorem ec41470_4617_1_552 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4617_1_444 p r) (Nat.mul (Nat.succ (nat_lit 20223)) ec41470_4617_1_353) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4617_1_446 p r ec41470_4617_1_353 Bool.false (nat_lit 20223) (ec41470_4617_1_545 p r)

private theorem ec41470_4617_1_553 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4617_1_444 p r) ec41470_4617_1_394 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4617_1_444 p r) (Nat.add ec41470_4617_1_278 ec41470_4617_1_394) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4617_1_448 p r ec41470_4617_1_278 ec41470_4617_1_394 Bool.false Bool.false (ec41470_4617_1_546 p r)

private theorem ec41470_4617_1_556 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4617_1_444 p r) (Nat.mul (Nat.succ (nat_lit 6714)) ec41470_4617_1_270) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4617_1_446 p r ec41470_4617_1_270 Bool.true (nat_lit 6714) (ec41470_4617_1_551 p r)

private theorem ec41470_4617_1_561 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4617_1_444 p r) (Nat.add ec41470_4617_1_148 ec41470_4617_1_163) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4617_1_447 p r ec41470_4617_1_192 (ec41470_4617_1_58 p) ec41470_4617_1_148 ec41470_4617_1_163 (ec41470_4617_1_441 p r ec41470_4617_1_10 ec41470_4617_1_192 ec41470_4617_1_79 (ec41470_4617_1_531 p r)) (ec41470_4617_1_529 p r) (ec41470_4617_1_513 p)

private theorem ec41470_4617_1_562 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4617_1_444 p r) (Nat.mul (Nat.succ (nat_lit 20223)) ec41470_4617_1_258) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4617_1_446 p r ec41470_4617_1_258 Bool.false (nat_lit 20223) (ec41470_4617_1_561 p r)

private theorem ec41470_4617_1_571 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4617_1_444 p r) ec41470_4617_1_313 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4617_1_444 p r) (Nat.add ec41470_4617_1_268 ec41470_4617_1_313) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4617_1_448 p r ec41470_4617_1_268 ec41470_4617_1_313 Bool.false Bool.false (ec41470_4617_1_562 p r)

private theorem ec41470_4617_1_600 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4617_1_444 p r) (Nat.add ec41470_4617_1_319 ec41470_4617_1_307) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4617_1_448 p r ec41470_4617_1_319 ec41470_4617_1_307 Bool.false Bool.false (ec41470_4617_1_446 p r ec41470_4617_1_309 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec41470_4617_1_444 p r) (ec41470_4617_1_134 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 56) (ec41470_4617_1_58 p)) ec41470_4617_1_212 ec41470_4617_1_172 (ec41470_4617_1_441 p r ec41470_4617_1_104 (ec41470_4617_1_134 p) (ec41470_4617_1_420 p) (ec41470_4617_1_506 p r)) (ec41470_4617_1_449 p r (ec41470_4617_1_58 p) ec41470_4617_1_163 (nat_lit 56) (ec41470_4617_1_529 p r)) (ec41470_4617_1_54 p ec41470_4617_1_36 ((by decide +kernel))).2.2.1)) (ec41470_4617_1_446 p r ec41470_4617_1_302 Bool.false (nat_lit 202239) (ec41470_4617_1_452 p r ec41470_4617_1_116 ec41470_4617_1_17 ec41470_4617_1_169 ec41470_4617_1_196 (ec41470_4617_1_526 p r) (ec41470_4617_1_445 p r ec41470_4617_1_93 ec41470_4617_1_17 (ec41470_4617_1_403 p) (ec41470_4617_1_516 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)))

private theorem ec41470_4617_1_617 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4617_1_444 p r) (Nat.add ec41470_4617_1_161 ec41470_4617_1_281) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4617_1_448 p r ec41470_4617_1_161 ec41470_4617_1_281 Bool.true Bool.true (ec41470_4617_1_446 p r ec41470_4617_1_150 Bool.true (nat_lit 463334) (ec41470_4617_1_451 p r OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_4617_1_43 (nat_lit 0) ec41470_4617_1_137 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_4617_1_444 p r)) (ec41470_4617_1_445 p r (nat_lit 1) ec41470_4617_1_43 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6511052)) (ec41470_4617_1_533 p r)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (ec41470_4617_1_556 p r)

private theorem ec41470_4617_1_631 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4617_1_444 p r) (Nat.add ec41470_4617_1_268 ec41470_4617_1_313) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4617_1_571 p r (ec41470_4617_1_446 p r ec41470_4617_1_306 Bool.false (nat_lit 127) (ec41470_4617_1_447 p r (ec41470_4617_1_130 p) (ec41470_4617_1_38 p r) ec41470_4617_1_153 ec41470_4617_1_218 (ec41470_4617_1_441 p r ec41470_4617_1_40 (ec41470_4617_1_130 p) ec41470_4617_1_248 (ec41470_4617_1_530 p r)) (ec41470_4617_1_445 p r ec41470_4617_1_113 (ec41470_4617_1_38 p r) (ec41470_4617_1_431 p) (ec41470_4617_1_442 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec41470_4617_1_122 p) (ec41470_4617_1_13 p r) (ec41470_4617_1_20 p r) (ec41470_4617_1_514 p))))

private theorem ec41470_4617_1_634 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4617_1_444 p r) (Nat.add ec41470_4617_1_280 ec41470_4617_1_359) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4617_1_448 p r ec41470_4617_1_280 ec41470_4617_1_359 Bool.false Bool.false (ec41470_4617_1_446 p r ec41470_4617_1_274 Bool.false (nat_lit 20223) (ec41470_4617_1_452 p r ec41470_4617_1_19 ec41470_4617_1_192 ec41470_4617_1_177 ec41470_4617_1_146 (ec41470_4617_1_441 p r ec41470_4617_1_78 ec41470_4617_1_19 (ec41470_4617_1_378 p) (ec41470_4617_1_520 p r)) (ec41470_4617_1_445 p r ec41470_4617_1_10 ec41470_4617_1_192 ec41470_4617_1_79 (ec41470_4617_1_531 p r)) ec41470_4617_1_295)) (ec41470_4617_1_552 p r)

private theorem ec41470_4617_1_666 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4617_1_444 p r) (Nat.add ec41470_4617_1_278 ec41470_4617_1_394) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4617_1_553 p r (ec41470_4617_1_600 p r)

private theorem ec41470_4617_1_672 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4617_1_444 p r) (Nat.add ec41470_4617_1_328 ec41470_4617_1_383) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4617_1_448 p r ec41470_4617_1_328 ec41470_4617_1_383 Bool.false Bool.false (ec41470_4617_1_446 p r ec41470_4617_1_320 Bool.false (nat_lit 20223) (ec41470_4617_1_452 p r ec41470_4617_1_46 ec41470_4617_1_23 ec41470_4617_1_214 ec41470_4617_1_191 (ec41470_4617_1_450 p r ec41470_4617_1_21 ec41470_4617_1_199 (nat_lit 10) (ec41470_4617_1_441 p r ec41470_4617_1_99 ec41470_4617_1_21 (ec41470_4617_1_412 p) (ec41470_4617_1_509 p r))) (ec41470_4617_1_445 p r ec41470_4617_1_92 ec41470_4617_1_23 (ec41470_4617_1_389 p) (ec41470_4617_1_519 p r)) ec41470_4617_1_63)) (ec41470_4617_1_631 p r)

private theorem ec41470_4617_1_678 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4617_1_444 p r) (Nat.add ec41470_4617_1_324 ec41470_4617_1_410) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4617_1_448 p r ec41470_4617_1_324 ec41470_4617_1_410 Bool.false Bool.false (ec41470_4617_1_446 p r ec41470_4617_1_315 Bool.false (nat_lit 789) (ec41470_4617_1_447 p r ec41470_4617_1_128 ec41470_4617_1_44 ec41470_4617_1_176 ec41470_4617_1_213 (ec41470_4617_1_450 p r ec41470_4617_1_116 ec41470_4617_1_169 (nat_lit 594) (ec41470_4617_1_526 p r)) (ec41470_4617_1_449 p r ec41470_4617_1_21 ec41470_4617_1_202 (nat_lit 256) (ec41470_4617_1_445 p r ec41470_4617_1_99 ec41470_4617_1_21 (ec41470_4617_1_412 p) (ec41470_4617_1_509 p r))) ec41470_4617_1_89)) (ec41470_4617_1_634 p r)

private theorem ec41470_4617_1_680 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4617_1_444 p r) ec41470_4617_1_424 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4617_1_444 p r) (Nat.add ec41470_4617_1_435 ec41470_4617_1_424) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4617_1_448 p r ec41470_4617_1_435 ec41470_4617_1_424 Bool.false Bool.false (ec41470_4617_1_678 p r)

private theorem ec41470_4617_1_729 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4617_1_444 p r) (Nat.add ec41470_4617_1_435 ec41470_4617_1_424) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4617_1_680 p r (ec41470_4617_1_672 p r)

private theorem ec41470_4617_1_746 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4617_1_444 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4617_1_444 p r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4617_1_444 p r) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4617_1_448 p r

private theorem ec41470_4617_1_749 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), Not (ec41470_4617_1_11 (ec41470_4617_1_120 p) (ec41470_4617_1_13 p r)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (h : Not (ec41470_4617_1_11 (ec41470_4617_1_120 p) (ec41470_4617_1_13 p r))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 6511052) ec41470_4617_1_123 (ec41470_4617_1_437 p r) (Nat.add ec41470_4617_1_476 ec41470_4617_1_479) (ec41470_4617_1_746 p r ec41470_4617_1_476 ec41470_4617_1_479 Bool.true Bool.false (ec41470_4617_1_746 p r ec41470_4617_1_413 ec41470_4617_1_423 Bool.true Bool.false (ec41470_4617_1_746 p r ec41470_4617_1_335 ec41470_4617_1_339 Bool.true Bool.true (ec41470_4617_1_446 p r ec41470_4617_1_334 Bool.true (nat_lit 127) (ec41470_4617_1_451 p r (ec41470_4617_1_748 p r) (ec41470_4617_1_134 p) ec41470_4617_1_221 ec41470_4617_1_216 (ec41470_4617_1_441 p r ec41470_4617_1_113 (ec41470_4617_1_748 p r) (ec41470_4617_1_431 p) (ec41470_4617_1_442 p r)) (ec41470_4617_1_445 p r ec41470_4617_1_104 (ec41470_4617_1_134 p) (ec41470_4617_1_420 p) (ec41470_4617_1_506 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec41470_4617_1_747 p r) (ec41470_4617_1_120 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec41470_4617_1_120 p) (ec41470_4617_1_747 p r) h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_4617_1_122 p) (ec41470_4617_1_747 p r) (ec41470_4617_1_514 p) (ec41470_4617_1_20 p r))))) (ec41470_4617_1_617 p r)) (ec41470_4617_1_666 p r)) (ec41470_4617_1_729 p r)) ((by decide +kernel))

private theorem ec41470_4617_1_750 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), ec41470_4617_1_11 (ec41470_4617_1_120 p) (ec41470_4617_1_13 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @Classical.byContradiction (ec41470_4617_1_11 (ec41470_4617_1_120 p) (ec41470_4617_1_13 p r)) (ec41470_4617_1_749 p r)

private theorem ec41470_4617_1_751 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (ec41470_4617_1_11 (ec41470_4617_1_13 p r) (ec41470_4617_1_119 p)) (ec41470_4617_1_11 (ec41470_4617_1_14 p r) (ec41470_4617_1_105 p)) → And (ec41470_4617_1_11 (ec41470_4617_1_120 p) (ec41470_4617_1_13 p r)) (And (ec41470_4617_1_11 (ec41470_4617_1_13 p r) (ec41470_4617_1_119 p)) (ec41470_4617_1_11 (ec41470_4617_1_14 p r) (ec41470_4617_1_105 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @And.intro (ec41470_4617_1_11 (ec41470_4617_1_120 p) (ec41470_4617_1_13 p r)) (And (ec41470_4617_1_11 (ec41470_4617_1_13 p r) (ec41470_4617_1_119 p)) (ec41470_4617_1_11 (ec41470_4617_1_14 p r) (ec41470_4617_1_105 p))) (ec41470_4617_1_750 p r)

private theorem ec41470_4703_1_16 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2.1

private theorem ec41470_4703_1_17 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r)) (And (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214)))))) (And (@LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r)) (And (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (@OAI.NumberTheory.ABC.Effective.Fold.Plan.bounds p r).2

private theorem ec41470_4703_1_20 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

private theorem ec41470_4703_1_22 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (ec41470_4703_1_17 p r).1

private theorem ec41470_4703_1_24 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214)))))) (And (@LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r)) (And (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (ec41470_4703_1_17 p r).2

private theorem ec41470_4703_1_48 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4703_1_31 p) n)) (@LT.lt Real Real.instLT (ec41470_4703_1_31 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4703_1_31 p) n)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec41470_4703_1_31 p)

private theorem ec41470_4703_1_50 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_4703_1_31 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4703_1_31 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_4703_1_31 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4703_1_31 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4703_1_31 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_4703_1_31 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_4703_1_31 p) → @LE.le Real Real.instLE (ec41470_4703_1_31 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4703_1_31 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec41470_4703_1_31 p)

private theorem ec41470_4703_1_58 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel))

private theorem ec41470_4703_1_75 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel))

private theorem ec41470_4703_1_78 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_4703_1_29)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_4703_1_29)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_4703_1_29 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_4703_1_29) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_4703_1_20 p ec41470_4703_1_29 ((by decide +kernel))).2

private theorem ec41470_4703_1_79 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_4703_1_28)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_4703_1_28)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_4703_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_4703_1_28) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_4703_1_20 p ec41470_4703_1_28 ((by decide +kernel))).2

private theorem ec41470_4703_1_80 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec41470_4703_1_88 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_4703_1_31 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4703_1_31 p) ec41470_4703_1_36)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4703_1_31 p) ec41470_4703_1_36)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_4703_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_4703_1_31 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_4703_1_31 p) → @LE.le Real Real.instLE (ec41470_4703_1_31 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4703_1_31 p) ec41470_4703_1_36) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_4703_1_50 p ec41470_4703_1_36 ((by decide +kernel))).2

private theorem ec41470_4703_1_89 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_4703_1_31 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4703_1_31 p) ec41470_4703_1_33)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4703_1_31 p) ec41470_4703_1_33)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_4703_1_33 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_4703_1_31 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_4703_1_31 p) → @LE.le Real Real.instLE (ec41470_4703_1_31 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4703_1_31 p) ec41470_4703_1_33) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_4703_1_50 p ec41470_4703_1_33 ((by decide +kernel))).2

private theorem ec41470_4703_1_90 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4703_1_31 p) ec41470_4703_1_33)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_4703_1_33 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_4703_1_31 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_4703_1_89 p).2.1

private theorem ec41470_4703_1_103 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec41470_4703_1_99 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec41470_4703_1_99 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec41470_4703_1_99

private theorem ec41470_4703_1_121 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_4703_1_110 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_4703_1_110 p))) (ec41470_4703_1_110 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec41470_4703_1_110 p)

private theorem ec41470_4703_1_123 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_4703_1_111 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_4703_1_111 p))) (ec41470_4703_1_111 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec41470_4703_1_111 p)

private theorem ec41470_4703_1_124 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_4703_1_110 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_4703_1_121 p).1

private theorem ec41470_4703_1_155 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec41470_4703_1_102 ec41470_4703_1_39) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec41470_4703_1_39) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec41470_4703_1_39) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec41470_4703_1_102 ec41470_4703_1_39 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec41470_4703_1_243 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_4703_1_118 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec41470_4703_1_124 p) (ec41470_4703_1_16 p)

private theorem ec41470_4703_1_250 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_4703_1_34 ec41470_4703_1_238 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_4703_1_34 ec41470_4703_1_238) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4703_1_34 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec41470_4703_1_34 ec41470_4703_1_238

private theorem ec41470_4703_1_253 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_4703_1_34 ec41470_4703_1_238 ec41470_4703_1_34 ec41470_4703_1_238 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec41470_4703_1_34 ec41470_4703_1_238

private theorem ec41470_4703_1_254 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_4703_1_34 ec41470_4703_1_238 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_4703_1_34 ec41470_4703_1_238) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4703_1_34 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec41470_4703_1_34 ec41470_4703_1_238

private theorem ec41470_4703_1_285 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_4703_1_179) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec41470_4703_1_179 Bool.false (nat_lit 10000000000) (nat_lit 1) ec41470_4703_1_155

private theorem ec41470_4703_1_392 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_4703_1_34 ec41470_4703_1_238 ec41470_4703_1_4 ec41470_4703_1_70 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec41470_4703_1_34 ec41470_4703_1_238 ec41470_4703_1_4 ec41470_4703_1_179 ec41470_4703_1_70 ec41470_4703_1_253

private theorem ec41470_4703_1_431 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6511052) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6511052) ec41470_4703_1_122 (ec41470_4703_1_428 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6511052) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6511052) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6511052) ec41470_4703_1_122 (ec41470_4703_1_428 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4703_1_122 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 6511052) ec41470_4703_1_122 (ec41470_4703_1_428 p r)

private theorem ec41470_4703_1_434 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6511052) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6511052) ec41470_4703_1_122 (ec41470_4703_1_428 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6511052) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6511052) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6511052) ec41470_4703_1_122 (ec41470_4703_1_428 p r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4703_1_122 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 6511052) ec41470_4703_1_122 (ec41470_4703_1_428 p r)

private theorem ec41470_4703_1_435 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6511052) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6511052) ec41470_4703_1_122 (ec41470_4703_1_428 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6511052) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6511052) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6511052) ec41470_4703_1_122 (ec41470_4703_1_428 p r) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 6511052) ec41470_4703_1_122 (ec41470_4703_1_428 p r)

private theorem ec41470_4703_1_436 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6511052) ec41470_4703_1_122 (ec41470_4703_1_428 p r) ec41470_4703_1_122 (ec41470_4703_1_428 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 6511052) ec41470_4703_1_122 (ec41470_4703_1_428 p r)

private theorem ec41470_4703_1_437 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_433 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_433 p r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_433 p r) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_4703_1_433 p r)

private theorem ec41470_4703_1_438 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_433 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_433 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_4703_1_433 p r)

private theorem ec41470_4703_1_439 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_433 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_433 p r) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_433 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_4703_1_433 p r)

private theorem ec41470_4703_1_440 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_433 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_433 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_4703_1_433 p r)

private theorem ec41470_4703_1_441 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_433 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_433 p r) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_433 p r) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_4703_1_433 p r)

private theorem ec41470_4703_1_442 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_433 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_433 p r) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_433 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_4703_1_433 p r)

private theorem ec41470_4703_1_443 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_433 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_433 p r) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_4703_1_433 p r)

private theorem ec41470_4703_1_448 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8921468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_4703_1_135 (ec41470_4703_1_447 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8921468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8921468) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8921468) ec41470_4703_1_135 (ec41470_4703_1_447 p r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4703_1_135 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 8921468) ec41470_4703_1_135 (ec41470_4703_1_447 p r)

private theorem ec41470_4703_1_449 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8921468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_4703_1_135 (ec41470_4703_1_447 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8921468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8921468) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_4703_1_135 (ec41470_4703_1_447 p r) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 8921468) ec41470_4703_1_135 (ec41470_4703_1_447 p r)

private theorem ec41470_4703_1_451 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_4703_1_135 (ec41470_4703_1_447 p r) ec41470_4703_1_135 (ec41470_4703_1_447 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 8921468) ec41470_4703_1_135 (ec41470_4703_1_447 p r)

private theorem ec41470_4703_1_452 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8921468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_4703_1_135 (ec41470_4703_1_447 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8921468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8921468) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8921468) ec41470_4703_1_135 (ec41470_4703_1_447 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4703_1_135 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 8921468) ec41470_4703_1_135 (ec41470_4703_1_447 p r)

private theorem ec41470_4703_1_453 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_4703_1_450 p r)

private theorem ec41470_4703_1_454 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_450 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_450 p r) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_4703_1_450 p r)

private theorem ec41470_4703_1_455 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_450 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_450 p r) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_4703_1_450 p r)

private theorem ec41470_4703_1_456 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_450 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_450 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_4703_1_450 p r)

private theorem ec41470_4703_1_457 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_4703_1_450 p r)

private theorem ec41470_4703_1_458 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_450 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_450 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_4703_1_450 p r)

private theorem ec41470_4703_1_459 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_450 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_450 p r) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_4703_1_450 p r)

private theorem ec41470_4703_1_460 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_450 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_450 p r) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec41470_4703_1_450 p r)

private theorem ec41470_4703_1_480 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 371626099369597994080924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 371626099369597994080924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 371626099369597994080924) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r)

private theorem ec41470_4703_1_482 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r) ec41470_4703_1_195 (ec41470_4703_1_479 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r)

private theorem ec41470_4703_1_483 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 371626099369597994080924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 371626099369597994080924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 371626099369597994080924) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4703_1_195 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r)

private theorem ec41470_4703_1_484 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 371626099369597994080924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 371626099369597994080924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 371626099369597994080924) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4703_1_195 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r)

private theorem ec41470_4703_1_485 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_4703_1_481 p r)

private theorem ec41470_4703_1_486 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec41470_4703_1_481 p r)

private theorem ec41470_4703_1_487 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_4703_1_481 p r)

private theorem ec41470_4703_1_488 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_4703_1_481 p r)

private theorem ec41470_4703_1_489 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_4703_1_481 p r)

private theorem ec41470_4703_1_490 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_4703_1_481 p r)

private theorem ec41470_4703_1_491 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_4703_1_481 p r)

private theorem ec41470_4703_1_492 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec41470_4703_1_481 p r)

private theorem ec41470_4703_1_493 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_4703_1_481 p r)

private theorem ec41470_4703_1_494 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6511052) ec41470_4703_1_122 (ec41470_4703_1_428 p r) ec41470_4703_1_107 (ec41470_4703_1_418 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_435 p r ec41470_4703_1_107 (ec41470_4703_1_38 p r) (ec41470_4703_1_418 p) (ec41470_4703_1_436 p r)

private theorem ec41470_4703_1_496 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_4703_1_135 (ec41470_4703_1_447 p r) ec41470_4703_1_115 (ec41470_4703_1_427 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_449 p r ec41470_4703_1_115 (ec41470_4703_1_234 p) (ec41470_4703_1_427 p r) (ec41470_4703_1_451 p r)

private theorem ec41470_4703_1_498 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6511052) ec41470_4703_1_122 (ec41470_4703_1_428 p r) ec41470_4703_1_98 (ec41470_4703_1_409 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_435 p r ec41470_4703_1_98 (ec41470_4703_1_126 p) (ec41470_4703_1_409 p) (ec41470_4703_1_494 p r)

private theorem ec41470_4703_1_499 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_4703_1_179 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec41470_4703_1_34 ec41470_4703_1_238 (Nat.add ec41470_4703_1_77 ec41470_4703_1_97) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_4703_1_179 (nat_lit 0) (ec41470_4703_1_46 ec41470_4703_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec41470_4703_1_251) (ec41470_4703_1_250 ec41470_4703_1_4 ec41470_4703_1_179 ec41470_4703_1_70 ec41470_4703_1_253) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_4703_1_251 ec41470_4703_1_77 ec41470_4703_1_97 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_4703_1_251 ec41470_4703_1_65 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_4703_1_251 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_4703_1_42 (nat_lit 0) ec41470_4703_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec41470_4703_1_251) (ec41470_4703_1_254 (nat_lit 1) ec41470_4703_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_4703_1_392) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_4703_1_251 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec41470_4703_1_42) ec41470_4703_1_179 ec41470_4703_1_64 ec41470_4703_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_4703_1_251 ec41470_4703_1_42 ec41470_4703_1_55 (nat_lit 10000000000) (ec41470_4703_1_250 (nat_lit 1) ec41470_4703_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_4703_1_392)) (ec41470_4703_1_254 ec41470_4703_1_4 ec41470_4703_1_179 ec41470_4703_1_70 ec41470_4703_1_253) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec41470_4703_1_179 ec41470_4703_1_42 Bool.false (nat_lit 10000000000) (nat_lit 0) ec41470_4703_1_155)))

private theorem ec41470_4703_1_501 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_4703_1_179) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_4703_1_31 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec41470_4703_1_179 (ec41470_4703_1_31 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 ec41470_4703_1_499

private theorem ec41470_4703_1_502 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_4703_1_31 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_4703_1_179 (ec41470_4703_1_31 p) ec41470_4703_1_499 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1

private theorem ec41470_4703_1_503 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4703_1_31 p) ec41470_4703_1_33) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_4703_1_89 p).1 (ec41470_4703_1_502 p)

private theorem ec41470_4703_1_504 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_4703_1_135 (ec41470_4703_1_447 p r) ec41470_4703_1_108 (ec41470_4703_1_419 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_449 p r ec41470_4703_1_108 (ec41470_4703_1_38 p r) (ec41470_4703_1_419 p) (ec41470_4703_1_496 p r)

private theorem ec41470_4703_1_505 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6511052) ec41470_4703_1_122 (ec41470_4703_1_428 p r) ec41470_4703_1_92 (ec41470_4703_1_401 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_435 p r ec41470_4703_1_92 ec41470_4703_1_19 (ec41470_4703_1_401 p) (ec41470_4703_1_498 p r)

private theorem ec41470_4703_1_506 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r) ec41470_4703_1_191 (ec41470_4703_1_477 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_480 p r ec41470_4703_1_191 (ec41470_4703_1_224 p) (ec41470_4703_1_477 p r) (ec41470_4703_1_482 p r)

private theorem ec41470_4703_1_507 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_4703_1_135 (ec41470_4703_1_447 p r) ec41470_4703_1_95 (ec41470_4703_1_408 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_449 p r ec41470_4703_1_95 (ec41470_4703_1_130 p) (ec41470_4703_1_408 p) (ec41470_4703_1_504 p r)

private theorem ec41470_4703_1_508 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6511052) ec41470_4703_1_122 (ec41470_4703_1_428 p r) ec41470_4703_1_86 (ec41470_4703_1_394 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_435 p r ec41470_4703_1_86 ec41470_4703_1_21 (ec41470_4703_1_394 p) (ec41470_4703_1_505 p r)

private theorem ec41470_4703_1_509 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6511052) ec41470_4703_1_122 (ec41470_4703_1_428 p r) ec41470_4703_1_82 (ec41470_4703_1_381 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_435 p r ec41470_4703_1_82 ec41470_4703_1_25 (ec41470_4703_1_381 p) (ec41470_4703_1_508 p r)

private theorem ec41470_4703_1_510 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_4703_1_135 (ec41470_4703_1_447 p r) ec41470_4703_1_94 (ec41470_4703_1_402 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_449 p r ec41470_4703_1_94 ec41470_4703_1_19 (ec41470_4703_1_402 p) (ec41470_4703_1_507 p r)

private theorem ec41470_4703_1_511 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6511052) ec41470_4703_1_122 (ec41470_4703_1_428 p r) ec41470_4703_1_69 (ec41470_4703_1_368 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_435 p r ec41470_4703_1_69 ec41470_4703_1_18 (ec41470_4703_1_368 p) (ec41470_4703_1_509 p r)

private theorem ec41470_4703_1_512 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_4703_1_135 (ec41470_4703_1_447 p r) ec41470_4703_1_85 (ec41470_4703_1_393 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_449 p r ec41470_4703_1_85 ec41470_4703_1_21 (ec41470_4703_1_393 p) (ec41470_4703_1_510 p r)

private theorem ec41470_4703_1_513 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8921468) ec41470_4703_1_135 (ec41470_4703_1_447 p r)) ec41470_4703_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4703_1_135 ec41470_4703_1_85) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_448 p r ec41470_4703_1_85 ec41470_4703_1_21 (ec41470_4703_1_393 p) (ec41470_4703_1_510 p r)

private theorem ec41470_4703_1_514 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6511052) ec41470_4703_1_122 (ec41470_4703_1_428 p r) ec41470_4703_1_61 (ec41470_4703_1_339 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_435 p r ec41470_4703_1_61 ec41470_4703_1_105 (ec41470_4703_1_339 p) (ec41470_4703_1_511 p r)

private theorem ec41470_4703_1_515 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6511052) ec41470_4703_1_122 (ec41470_4703_1_428 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_4703_1_105) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4703_1_122 ec41470_4703_1_61) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_431 p r ec41470_4703_1_61 ec41470_4703_1_105 (ec41470_4703_1_339 p) (ec41470_4703_1_511 p r)

private theorem ec41470_4703_1_516 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r) ec41470_4703_1_182 (ec41470_4703_1_475 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_480 p r ec41470_4703_1_182 (ec41470_4703_1_41 p r) (ec41470_4703_1_475 p) (ec41470_4703_1_506 p r)

private theorem ec41470_4703_1_517 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_4703_1_135 (ec41470_4703_1_447 p r) ec41470_4703_1_81 (ec41470_4703_1_380 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_449 p r ec41470_4703_1_81 ec41470_4703_1_25 (ec41470_4703_1_380 p) (ec41470_4703_1_512 p r)

private theorem ec41470_4703_1_518 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6511052) ec41470_4703_1_122 (ec41470_4703_1_428 p r)) (ec41470_4703_1_54 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4703_1_122 ec41470_4703_1_56) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_434 p r ec41470_4703_1_56 (ec41470_4703_1_54 p) (ec41470_4703_1_323 p) (ec41470_4703_1_514 p r)

private theorem ec41470_4703_1_519 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6511052) ec41470_4703_1_122 (ec41470_4703_1_428 p r) ec41470_4703_1_56 (ec41470_4703_1_323 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_435 p r ec41470_4703_1_56 (ec41470_4703_1_54 p) (ec41470_4703_1_323 p) (ec41470_4703_1_514 p r)

private theorem ec41470_4703_1_520 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6511052) ec41470_4703_1_122 (ec41470_4703_1_428 p r) ec41470_4703_1_37 ec41470_4703_1_245 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_435 p r ec41470_4703_1_37 (ec41470_4703_1_129 p) ec41470_4703_1_245 (ec41470_4703_1_519 p r)

private theorem ec41470_4703_1_521 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_4703_1_135 (ec41470_4703_1_447 p r) ec41470_4703_1_73 (ec41470_4703_1_369 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_449 p r ec41470_4703_1_73 ec41470_4703_1_18 (ec41470_4703_1_369 p) (ec41470_4703_1_517 p r)

private theorem ec41470_4703_1_522 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6511052) ec41470_4703_1_122 (ec41470_4703_1_428 p r) ec41470_4703_1_11 ec41470_4703_1_68 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_435 p r ec41470_4703_1_11 ec41470_4703_1_187 ec41470_4703_1_68 (ec41470_4703_1_520 p r)

private theorem ec41470_4703_1_523 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_4703_1_135 (ec41470_4703_1_447 p r) ec41470_4703_1_63 (ec41470_4703_1_340 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_449 p r ec41470_4703_1_63 ec41470_4703_1_105 (ec41470_4703_1_340 p) (ec41470_4703_1_521 p r)

private theorem ec41470_4703_1_524 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8921468) ec41470_4703_1_135 (ec41470_4703_1_447 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_4703_1_105) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4703_1_135 ec41470_4703_1_63) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_452 p r ec41470_4703_1_63 ec41470_4703_1_105 (ec41470_4703_1_340 p) (ec41470_4703_1_521 p r)

private theorem ec41470_4703_1_525 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r) ec41470_4703_1_176 (ec41470_4703_1_473 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_480 p r ec41470_4703_1_176 (ec41470_4703_1_52 p) (ec41470_4703_1_473 p) (ec41470_4703_1_516 p r)

private theorem ec41470_4703_1_526 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_4703_1_135 (ec41470_4703_1_447 p r) ec41470_4703_1_53 (ec41470_4703_1_325 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_449 p r ec41470_4703_1_53 (ec41470_4703_1_54 p) (ec41470_4703_1_325 p) (ec41470_4703_1_523 p r)

private theorem ec41470_4703_1_527 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8921468) ec41470_4703_1_135 (ec41470_4703_1_447 p r)) (ec41470_4703_1_54 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4703_1_135 ec41470_4703_1_53) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_448 p r ec41470_4703_1_53 (ec41470_4703_1_54 p) (ec41470_4703_1_325 p) (ec41470_4703_1_523 p r)

private theorem ec41470_4703_1_528 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_4703_1_135 (ec41470_4703_1_447 p r) ec41470_4703_1_32 ec41470_4703_1_244 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_449 p r ec41470_4703_1_32 (ec41470_4703_1_129 p) ec41470_4703_1_244 (ec41470_4703_1_526 p r)

private theorem ec41470_4703_1_529 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_4703_1_135 (ec41470_4703_1_447 p r) ec41470_4703_1_7 ec41470_4703_1_74 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_449 p r ec41470_4703_1_7 ec41470_4703_1_187 ec41470_4703_1_74 (ec41470_4703_1_528 p r)

private theorem ec41470_4703_1_530 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r) ec41470_4703_1_168 (ec41470_4703_1_471 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_480 p r ec41470_4703_1_168 (ec41470_4703_1_127 p) (ec41470_4703_1_471 p) (ec41470_4703_1_525 p r)

private theorem ec41470_4703_1_531 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r) ec41470_4703_1_158 (ec41470_4703_1_468 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_480 p r ec41470_4703_1_158 (ec41470_4703_1_131 p) (ec41470_4703_1_468 p) (ec41470_4703_1_530 p r)

private theorem ec41470_4703_1_532 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r) ec41470_4703_1_150 (ec41470_4703_1_466 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_480 p r ec41470_4703_1_150 (ec41470_4703_1_104 p) (ec41470_4703_1_466 p) (ec41470_4703_1_531 p r)

private theorem ec41470_4703_1_533 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_4703_1_18 ec41470_4703_1_67 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_433 p r) (Nat.add ec41470_4703_1_307 ec41470_4703_1_175) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_442 p r ec41470_4703_1_67 ec41470_4703_1_18 ec41470_4703_1_307 ec41470_4703_1_175 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec41470_4703_1_433 p r) ec41470_4703_1_45 ec41470_4703_1_25 ec41470_4703_1_194 ec41470_4703_1_185 (ec41470_4703_1_438 p r ec41470_4703_1_21 ec41470_4703_1_192 (nat_lit 10) (ec41470_4703_1_431 p r ec41470_4703_1_86 ec41470_4703_1_21 (ec41470_4703_1_394 p) (ec41470_4703_1_505 p r))) (ec41470_4703_1_431 p r ec41470_4703_1_82 ec41470_4703_1_25 (ec41470_4703_1_381 p) (ec41470_4703_1_508 p r))) (ec41470_4703_1_434 p r ec41470_4703_1_69 ec41470_4703_1_18 (ec41470_4703_1_368 p) (ec41470_4703_1_509 p r))

private theorem ec41470_4703_1_534 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_433 p r) (Nat.add ec41470_4703_1_307 ec41470_4703_1_175) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_533 p r ec41470_4703_1_75

private theorem ec41470_4703_1_535 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_433 p r) (Nat.mul (Nat.succ (nat_lit 127)) ec41470_4703_1_268) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_443 p r ec41470_4703_1_268 Bool.false (nat_lit 127) (ec41470_4703_1_442 p r (ec41470_4703_1_60 p) (ec41470_4703_1_129 p) ec41470_4703_1_164 ec41470_4703_1_149 (ec41470_4703_1_438 p r (ec41470_4703_1_54 p) ec41470_4703_1_157 (nat_lit 214) (ec41470_4703_1_431 p r ec41470_4703_1_56 (ec41470_4703_1_54 p) (ec41470_4703_1_323 p) (ec41470_4703_1_514 p r))) (ec41470_4703_1_434 p r ec41470_4703_1_37 (ec41470_4703_1_129 p) ec41470_4703_1_245 (ec41470_4703_1_519 p r)) (ec41470_4703_1_90 p))

private theorem ec41470_4703_1_536 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_4703_1_111 p) ec41470_4703_1_59) ec41470_4703_1_332 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_4703_1_131 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_4703_1_111 p) ec41470_4703_1_59) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_298 ec41470_4703_1_332) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_490 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_4703_1_131 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_4703_1_111 p) ec41470_4703_1_59) ec41470_4703_1_298 ec41470_4703_1_332 (ec41470_4703_1_488 p r (ec41470_4703_1_131 p) ec41470_4703_1_292 (nat_lit 65536) (ec41470_4703_1_484 p r ec41470_4703_1_158 (ec41470_4703_1_131 p) (ec41470_4703_1_468 p) (ec41470_4703_1_530 p r)))

private theorem ec41470_4703_1_537 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) ec41470_4703_1_311 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) (Nat.add ec41470_4703_1_322 ec41470_4703_1_311) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_453 p r ec41470_4703_1_322 ec41470_4703_1_311 Bool.false Bool.false (ec41470_4703_1_457 p r ec41470_4703_1_313 Bool.false (nat_lit 3199) (ec41470_4703_1_454 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 220) (ec41470_4703_1_54 p)) (ec41470_4703_1_130 p) ec41470_4703_1_178 ec41470_4703_1_216 (ec41470_4703_1_458 p r (ec41470_4703_1_54 p) ec41470_4703_1_165 (nat_lit 220) (ec41470_4703_1_452 p r ec41470_4703_1_53 (ec41470_4703_1_54 p) (ec41470_4703_1_325 p) (ec41470_4703_1_523 p r))) (ec41470_4703_1_448 p r ec41470_4703_1_95 (ec41470_4703_1_130 p) (ec41470_4703_1_408 p) (ec41470_4703_1_504 p r)) (ec41470_4703_1_88 p).2.1))

private theorem ec41470_4703_1_538 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) (Nat.mul (Nat.succ (nat_lit 749)) ec41470_4703_1_320) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_457 p r ec41470_4703_1_320 Bool.false (nat_lit 749) (ec41470_4703_1_455 p r ec41470_4703_1_119 ec41470_4703_1_43 ec41470_4703_1_184 ec41470_4703_1_211 (ec41470_4703_1_458 p r ec41470_4703_1_105 ec41470_4703_1_171 (nat_lit 594) (ec41470_4703_1_524 p r)) (ec41470_4703_1_456 p r ec41470_4703_1_19 ec41470_4703_1_210 (nat_lit 256) (ec41470_4703_1_448 p r ec41470_4703_1_94 ec41470_4703_1_19 (ec41470_4703_1_402 p) (ec41470_4703_1_507 p r))) ec41470_4703_1_80)

private theorem ec41470_4703_1_539 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_450 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_4703_1_129 p) ec41470_4703_1_21) (Nat.add ec41470_4703_1_159 ec41470_4703_1_197) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec41470_4703_1_450 p r) (ec41470_4703_1_129 p) ec41470_4703_1_21 ec41470_4703_1_159 ec41470_4703_1_197 (ec41470_4703_1_448 p r ec41470_4703_1_32 (ec41470_4703_1_129 p) ec41470_4703_1_244 (ec41470_4703_1_526 p r)) (ec41470_4703_1_513 p r)

private theorem ec41470_4703_1_540 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT ec41470_4703_1_57 ec41470_4703_1_120 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_433 p r) (Nat.add ec41470_4703_1_145 ec41470_4703_1_173) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_441 p r ec41470_4703_1_57 ec41470_4703_1_120 ec41470_4703_1_145 ec41470_4703_1_173 (ec41470_4703_1_438 p r ec41470_4703_1_42 ec41470_4703_1_134 (nat_lit 69) (ec41470_4703_1_431 p r (nat_lit 1) ec41470_4703_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6511052)) (ec41470_4703_1_522 p r))) (ec41470_4703_1_440 p r ec41470_4703_1_105 ec41470_4703_1_167 (nat_lit 100) (ec41470_4703_1_434 p r ec41470_4703_1_61 ec41470_4703_1_105 (ec41470_4703_1_339 p) (ec41470_4703_1_511 p r)))

private theorem ec41470_4703_1_541 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_433 p r) (Nat.add ec41470_4703_1_145 ec41470_4703_1_173) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_540 p r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1

private theorem ec41470_4703_1_542 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) ec41470_4703_1_21 ec41470_4703_1_248 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_4703_1_104 p) ec41470_4703_1_21) (Nat.add ec41470_4703_1_289 ec41470_4703_1_248) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_486 p r (ec41470_4703_1_104 p) ec41470_4703_1_21 ec41470_4703_1_289 ec41470_4703_1_248 (ec41470_4703_1_483 p r ec41470_4703_1_150 (ec41470_4703_1_104 p) (ec41470_4703_1_466 p) (ec41470_4703_1_531 p r))

private theorem ec41470_4703_1_543 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec41470_4703_1_23 p)) ec41470_4703_1_280 → @Eq Real (ec41470_4703_1_104 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec41470_4703_1_23 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_288 ec41470_4703_1_280) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_492 p r (ec41470_4703_1_104 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec41470_4703_1_23 p)) ec41470_4703_1_288 ec41470_4703_1_280 (ec41470_4703_1_484 p r ec41470_4703_1_150 (ec41470_4703_1_104 p) (ec41470_4703_1_466 p) (ec41470_4703_1_531 p r))

private theorem ec41470_4703_1_544 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_433 p r) (Nat.mul (Nat.succ (nat_lit 20223)) ec41470_4703_1_350) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_443 p r ec41470_4703_1_350 Bool.false (nat_lit 20223) (ec41470_4703_1_534 p r)

private theorem ec41470_4703_1_545 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_433 p r) ec41470_4703_1_385 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_433 p r) (Nat.add ec41470_4703_1_273 ec41470_4703_1_385) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_437 p r ec41470_4703_1_273 ec41470_4703_1_385 Bool.false Bool.false (ec41470_4703_1_535 p r)

private theorem ec41470_4703_1_546 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r) ec41470_4703_1_143 (ec41470_4703_1_461 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_480 p r ec41470_4703_1_143 (ec41470_4703_1_54 p) (ec41470_4703_1_461 p) (ec41470_4703_1_532 p r)

private theorem ec41470_4703_1_547 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_4703_1_54 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4703_1_195 ec41470_4703_1_143) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_484 p r ec41470_4703_1_143 (ec41470_4703_1_54 p) (ec41470_4703_1_461 p) (ec41470_4703_1_532 p r)

private theorem ec41470_4703_1_548 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r)) (ec41470_4703_1_54 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4703_1_195 ec41470_4703_1_143) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_483 p r ec41470_4703_1_143 (ec41470_4703_1_54 p) (ec41470_4703_1_461 p) (ec41470_4703_1_532 p r)

private theorem ec41470_4703_1_549 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_433 p r) (Nat.mul (Nat.succ (nat_lit 6714)) ec41470_4703_1_261) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_443 p r ec41470_4703_1_261 Bool.true (nat_lit 6714) (ec41470_4703_1_541 p r)

private theorem ec41470_4703_1_550 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) ec41470_4703_1_405 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) (Nat.add ec41470_4703_1_326 ec41470_4703_1_405) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_453 p r ec41470_4703_1_326 ec41470_4703_1_405 Bool.false Bool.false (ec41470_4703_1_538 p r)

private theorem ec41470_4703_1_551 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_433 p r) (Nat.add ec41470_4703_1_147 ec41470_4703_1_160) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_439 p r ec41470_4703_1_187 (ec41470_4703_1_54 p) ec41470_4703_1_147 ec41470_4703_1_160 (ec41470_4703_1_431 p r ec41470_4703_1_11 ec41470_4703_1_187 ec41470_4703_1_68 (ec41470_4703_1_520 p r)) (ec41470_4703_1_518 p r) (ec41470_4703_1_501 p)

private theorem ec41470_4703_1_552 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec41470_4703_1_54 p))) (Nat.mul (nat_lit 300) ec41470_4703_1_282) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_488 p r (ec41470_4703_1_54 p) ec41470_4703_1_282 (nat_lit 300) (ec41470_4703_1_547 p r)

private theorem ec41470_4703_1_553 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_433 p r) (Nat.mul (Nat.succ (nat_lit 20223)) ec41470_4703_1_256) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_443 p r ec41470_4703_1_256 Bool.false (nat_lit 20223) (ec41470_4703_1_551 p r)

private theorem ec41470_4703_1_554 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_4703_1_187 ec41470_4703_1_18 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) (Nat.add ec41470_4703_1_180 ec41470_4703_1_151) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_454 p r ec41470_4703_1_18 ec41470_4703_1_187 ec41470_4703_1_180 ec41470_4703_1_151 (ec41470_4703_1_452 p r ec41470_4703_1_73 ec41470_4703_1_18 (ec41470_4703_1_369 p) (ec41470_4703_1_517 p r)) (ec41470_4703_1_448 p r ec41470_4703_1_7 ec41470_4703_1_187 ec41470_4703_1_74 (ec41470_4703_1_528 p r))

private theorem ec41470_4703_1_555 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) (Nat.add ec41470_4703_1_180 ec41470_4703_1_151) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_554 p r ec41470_4703_1_285

private theorem ec41470_4703_1_556 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r)) ec41470_4703_1_187 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4703_1_195 ec41470_4703_1_136) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_483 p r ec41470_4703_1_136 ec41470_4703_1_187 (ec41470_4703_1_445 p) (ec41470_4703_1_546 p r)

private theorem ec41470_4703_1_557 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_4703_1_187) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4703_1_195 ec41470_4703_1_136) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_484 p r ec41470_4703_1_136 ec41470_4703_1_187 (ec41470_4703_1_445 p) (ec41470_4703_1_546 p r)

private theorem ec41470_4703_1_558 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r) ec41470_4703_1_136 (ec41470_4703_1_445 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_480 p r ec41470_4703_1_136 ec41470_4703_1_187 (ec41470_4703_1_445 p) (ec41470_4703_1_546 p r)

private theorem ec41470_4703_1_559 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_4703_1_234 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_4703_1_129 p) ec41470_4703_1_21) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) (Nat.add ec41470_4703_1_232 ec41470_4703_1_291) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_460 p r (ec41470_4703_1_234 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_4703_1_129 p) ec41470_4703_1_21) ec41470_4703_1_232 ec41470_4703_1_291 (ec41470_4703_1_452 p r ec41470_4703_1_115 (ec41470_4703_1_234 p) (ec41470_4703_1_427 p r) (ec41470_4703_1_451 p r)) (ec41470_4703_1_539 p r)

private theorem ec41470_4703_1_560 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_433 p r) ec41470_4703_1_305 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_433 p r) (Nat.add ec41470_4703_1_260 ec41470_4703_1_305) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_437 p r ec41470_4703_1_260 ec41470_4703_1_305 Bool.false Bool.false (ec41470_4703_1_553 p r)

private theorem ec41470_4703_1_561 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) (Nat.mul (Nat.succ (nat_lit 19199)) ec41470_4703_1_279) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_457 p r ec41470_4703_1_279 Bool.false (nat_lit 19199) (ec41470_4703_1_555 p r)

private theorem ec41470_4703_1_562 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) (ec41470_4703_1_131 p) ec41470_4703_1_294 → @Eq Real (ec41470_4703_1_131 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec41470_4703_1_54 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_290 ec41470_4703_1_294) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_493 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec41470_4703_1_54 p)) (ec41470_4703_1_131 p) ec41470_4703_1_290 ec41470_4703_1_294 (ec41470_4703_1_552 p r)

private theorem ec41470_4703_1_563 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_4703_1_129 p) (ec41470_4703_1_60 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) (Nat.add ec41470_4703_1_161 ec41470_4703_1_177) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_460 p r (ec41470_4703_1_129 p) (ec41470_4703_1_60 p) ec41470_4703_1_161 ec41470_4703_1_177 (ec41470_4703_1_452 p r ec41470_4703_1_32 (ec41470_4703_1_129 p) ec41470_4703_1_244 (ec41470_4703_1_526 p r)) (ec41470_4703_1_456 p r (ec41470_4703_1_54 p) ec41470_4703_1_169 (nat_lit 214) (ec41470_4703_1_527 p r))

private theorem ec41470_4703_1_564 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) (Nat.add ec41470_4703_1_161 ec41470_4703_1_177) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_563 p r (ec41470_4703_1_90 p)

private theorem ec41470_4703_1_565 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE ec41470_4703_1_187 (ec41470_4703_1_54 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) (Nat.add ec41470_4703_1_154 ec41470_4703_1_169) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_455 p r ec41470_4703_1_187 (ec41470_4703_1_54 p) ec41470_4703_1_154 ec41470_4703_1_169 (ec41470_4703_1_452 p r ec41470_4703_1_7 ec41470_4703_1_187 ec41470_4703_1_74 (ec41470_4703_1_528 p r)) (ec41470_4703_1_527 p r)

private theorem ec41470_4703_1_566 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) (ec41470_4703_1_54 p) ec41470_4703_1_283 → @LE.le Real Real.instLE ec41470_4703_1_187 (ec41470_4703_1_54 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_276 ec41470_4703_1_283) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_487 p r ec41470_4703_1_187 (ec41470_4703_1_54 p) ec41470_4703_1_276 ec41470_4703_1_283 (ec41470_4703_1_557 p r)

private theorem ec41470_4703_1_567 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) ec41470_4703_1_363 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) (Nat.add ec41470_4703_1_286 ec41470_4703_1_363) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_453 p r ec41470_4703_1_286 ec41470_4703_1_363 Bool.false Bool.false (ec41470_4703_1_561 p r)

private theorem ec41470_4703_1_568 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r) ec41470_4703_1_117 (ec41470_4703_1_430 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_480 p r ec41470_4703_1_117 (ec41470_4703_1_23 p) (ec41470_4703_1_430 p) (ec41470_4703_1_558 p r)

private theorem ec41470_4703_1_569 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_4703_1_23 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4703_1_195 ec41470_4703_1_117) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_484 p r ec41470_4703_1_117 (ec41470_4703_1_23 p) (ec41470_4703_1_430 p) (ec41470_4703_1_558 p r)

private theorem ec41470_4703_1_570 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r)) (ec41470_4703_1_23 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4703_1_195 ec41470_4703_1_117) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_483 p r ec41470_4703_1_117 (ec41470_4703_1_23 p) (ec41470_4703_1_430 p) (ec41470_4703_1_558 p r)

private theorem ec41470_4703_1_571 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) (Nat.mul (Nat.succ (nat_lit 3199)) ec41470_4703_1_277) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_457 p r ec41470_4703_1_277 Bool.false (nat_lit 3199) (ec41470_4703_1_564 p r)

private theorem ec41470_4703_1_572 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT ec41470_4703_1_57 ec41470_4703_1_120 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) (Nat.add ec41470_4703_1_152 ec41470_4703_1_186) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_459 p r ec41470_4703_1_57 ec41470_4703_1_120 ec41470_4703_1_152 ec41470_4703_1_186 (ec41470_4703_1_458 p r ec41470_4703_1_42 ec41470_4703_1_144 (nat_lit 69) (ec41470_4703_1_452 p r (nat_lit 1) ec41470_4703_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8921468)) (ec41470_4703_1_529 p r))) (ec41470_4703_1_456 p r ec41470_4703_1_105 ec41470_4703_1_174 (nat_lit 100) (ec41470_4703_1_448 p r ec41470_4703_1_63 ec41470_4703_1_105 (ec41470_4703_1_340 p) (ec41470_4703_1_521 p r)))

private theorem ec41470_4703_1_573 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) (Nat.add ec41470_4703_1_152 ec41470_4703_1_186) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_572 p r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1

private theorem ec41470_4703_1_574 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) (Nat.add ec41470_4703_1_232 ec41470_4703_1_291) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_559 p r ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_4703_1_229 p) (ec41470_4703_1_113 p) Bool.false (nat_lit 2) (nat_lit 1) (ec41470_4703_1_103 (ec41470_4703_1_113 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 2))) ((by decide +kernel))).1 (ec41470_4703_1_503 p))

private theorem ec41470_4703_1_575 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) ec41470_4703_1_390 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) (Nat.add ec41470_4703_1_287 ec41470_4703_1_390) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_453 p r ec41470_4703_1_287 ec41470_4703_1_390 Bool.false Bool.false (ec41470_4703_1_571 p r)

private theorem ec41470_4703_1_576 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_4703_1_18 ec41470_4703_1_67 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) (Nat.add ec41470_4703_1_319 ec41470_4703_1_183) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_454 p r ec41470_4703_1_67 ec41470_4703_1_18 ec41470_4703_1_319 ec41470_4703_1_183 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec41470_4703_1_450 p r) ec41470_4703_1_45 ec41470_4703_1_25 ec41470_4703_1_209 ec41470_4703_1_189 (ec41470_4703_1_458 p r ec41470_4703_1_21 ec41470_4703_1_193 (nat_lit 10) (ec41470_4703_1_452 p r ec41470_4703_1_85 ec41470_4703_1_21 (ec41470_4703_1_393 p) (ec41470_4703_1_510 p r))) (ec41470_4703_1_452 p r ec41470_4703_1_81 ec41470_4703_1_25 (ec41470_4703_1_380 p) (ec41470_4703_1_512 p r))) (ec41470_4703_1_448 p r ec41470_4703_1_73 ec41470_4703_1_18 (ec41470_4703_1_369 p) (ec41470_4703_1_517 p r))

private theorem ec41470_4703_1_577 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec41470_4703_1_23 p))) (Nat.mul (nat_lit 1000) ec41470_4703_1_270) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_488 p r (ec41470_4703_1_23 p) ec41470_4703_1_270 (nat_lit 1000) (ec41470_4703_1_569 p r)

private theorem ec41470_4703_1_578 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec41470_4703_1_23 p)) (Nat.mul (nat_lit 100) ec41470_4703_1_269) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_485 p r (ec41470_4703_1_23 p) ec41470_4703_1_269 (nat_lit 100) (ec41470_4703_1_570 p r)

private theorem ec41470_4703_1_579 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) (Nat.add ec41470_4703_1_319 ec41470_4703_1_183) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_576 p r ec41470_4703_1_75

private theorem ec41470_4703_1_580 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) (Nat.mul (Nat.succ (nat_lit 6342)) ec41470_4703_1_278) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_457 p r ec41470_4703_1_278 Bool.true (nat_lit 6342) (ec41470_4703_1_573 p r)

private theorem ec41470_4703_1_581 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_4703_1_127 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec41470_4703_1_52 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_306 ec41470_4703_1_296) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_493 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec41470_4703_1_52 p)) (ec41470_4703_1_127 p) ec41470_4703_1_306 ec41470_4703_1_296 (ec41470_4703_1_488 p r (ec41470_4703_1_52 p) ec41470_4703_1_301 (nat_lit 10000) (ec41470_4703_1_484 p r ec41470_4703_1_176 (ec41470_4703_1_52 p) (ec41470_4703_1_473 p) (ec41470_4703_1_516 p r))) (ec41470_4703_1_483 p r ec41470_4703_1_168 (ec41470_4703_1_127 p) (ec41470_4703_1_471 p) (ec41470_4703_1_525 p r))

private theorem ec41470_4703_1_582 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_306 ec41470_4703_1_296) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_581 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec41470_4703_1_35 p) ec41470_4703_1_30 ((by decide +kernel))).2.2.1

private theorem ec41470_4703_1_583 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r)) (ec41470_4703_1_106 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4703_1_195 ec41470_4703_1_109) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_483 p r ec41470_4703_1_109 (ec41470_4703_1_106 p) (ec41470_4703_1_420 p) (ec41470_4703_1_568 p r)

private theorem ec41470_4703_1_584 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r) ec41470_4703_1_109 (ec41470_4703_1_420 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_480 p r ec41470_4703_1_109 (ec41470_4703_1_106 p) (ec41470_4703_1_420 p) (ec41470_4703_1_568 p r)

private theorem ec41470_4703_1_585 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_4703_1_106 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4703_1_195 ec41470_4703_1_109) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_484 p r ec41470_4703_1_109 (ec41470_4703_1_106 p) (ec41470_4703_1_420 p) (ec41470_4703_1_568 p r)

private theorem ec41470_4703_1_586 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) (Nat.mul (Nat.succ (nat_lit 3199)) ec41470_4703_1_361) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_457 p r ec41470_4703_1_361 Bool.false (nat_lit 3199) (ec41470_4703_1_574 p r)

private theorem ec41470_4703_1_587 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) (Nat.add ec41470_4703_1_154 ec41470_4703_1_169) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_565 p r (ec41470_4703_1_501 p)

private theorem ec41470_4703_1_588 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) (Nat.mul (Nat.succ (nat_lit 19199)) ec41470_4703_1_358) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_457 p r ec41470_4703_1_358 Bool.false (nat_lit 19199) (ec41470_4703_1_579 p r)

private theorem ec41470_4703_1_589 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_433 p r) (Nat.add ec41470_4703_1_312 ec41470_4703_1_299) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_437 p r ec41470_4703_1_312 ec41470_4703_1_299 Bool.false Bool.false (ec41470_4703_1_443 p r ec41470_4703_1_300 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec41470_4703_1_433 p r) (ec41470_4703_1_126 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 56) (ec41470_4703_1_54 p)) ec41470_4703_1_207 ec41470_4703_1_163 (ec41470_4703_1_431 p r ec41470_4703_1_98 (ec41470_4703_1_126 p) (ec41470_4703_1_409 p) (ec41470_4703_1_494 p r)) (ec41470_4703_1_440 p r (ec41470_4703_1_54 p) ec41470_4703_1_160 (nat_lit 56) (ec41470_4703_1_518 p r)) (ec41470_4703_1_50 p ec41470_4703_1_26 ((by decide +kernel))).2.2.1)) (ec41470_4703_1_443 p r ec41470_4703_1_293 Bool.false (nat_lit 202239) (ec41470_4703_1_442 p r ec41470_4703_1_105 ec41470_4703_1_21 ec41470_4703_1_166 ec41470_4703_1_190 (ec41470_4703_1_515 p r) (ec41470_4703_1_434 p r ec41470_4703_1_86 ec41470_4703_1_21 (ec41470_4703_1_394 p) (ec41470_4703_1_505 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)))

private theorem ec41470_4703_1_590 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) (Nat.mul (Nat.succ (nat_lit 19199)) ec41470_4703_1_262) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_457 p r ec41470_4703_1_262 Bool.false (nat_lit 19199) (ec41470_4703_1_587 p r)

private theorem ec41470_4703_1_591 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) ec41470_4703_1_342 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) (Nat.add ec41470_4703_1_364 ec41470_4703_1_342) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_453 p r ec41470_4703_1_364 ec41470_4703_1_342 Bool.false Bool.true (ec41470_4703_1_586 p r)

private theorem ec41470_4703_1_592 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) (ec41470_4703_1_106 p) ec41470_4703_1_267 → @Eq Real (ec41470_4703_1_106 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec41470_4703_1_23 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_281 ec41470_4703_1_267) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_493 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec41470_4703_1_23 p)) (ec41470_4703_1_106 p) ec41470_4703_1_281 ec41470_4703_1_267 (ec41470_4703_1_577 p r)

private theorem ec41470_4703_1_593 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.mul (Nat.succ (nat_lit 5898239999)) ec41470_4703_1_384) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_491 p r ec41470_4703_1_384 Bool.false (nat_lit 5898239999) (ec41470_4703_1_582 p r)

private theorem ec41470_4703_1_594 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) (ec41470_4703_1_41 p r) ec41470_4703_1_310 → @LT.lt Real Real.instLT (ec41470_4703_1_106 p) (ec41470_4703_1_41 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_265 ec41470_4703_1_310) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_490 p r (ec41470_4703_1_106 p) (ec41470_4703_1_41 p r) ec41470_4703_1_265 ec41470_4703_1_310 (ec41470_4703_1_585 p r)

private theorem ec41470_4703_1_595 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_4703_1_19) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4703_1_195 ec41470_4703_1_96) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_484 p r ec41470_4703_1_96 ec41470_4703_1_19 (ec41470_4703_1_415 p) (ec41470_4703_1_584 p r)

private theorem ec41470_4703_1_596 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r) ec41470_4703_1_96 (ec41470_4703_1_415 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_480 p r ec41470_4703_1_96 ec41470_4703_1_19 (ec41470_4703_1_415 p) (ec41470_4703_1_584 p r)

private theorem ec41470_4703_1_597 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r)) ec41470_4703_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4703_1_195 ec41470_4703_1_96) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_483 p r ec41470_4703_1_96 ec41470_4703_1_19 (ec41470_4703_1_415 p) (ec41470_4703_1_584 p r)

private theorem ec41470_4703_1_598 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_4703_1_19) (Nat.mul (nat_lit 256) ec41470_4703_1_259) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_485 p r ec41470_4703_1_19 ec41470_4703_1_259 (nat_lit 256) (ec41470_4703_1_597 p r)

private theorem ec41470_4703_1_599 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_4703_1_19)) (Nat.mul (nat_lit 10) ec41470_4703_1_258) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_488 p r ec41470_4703_1_19 ec41470_4703_1_258 (nat_lit 10) (ec41470_4703_1_595 p r)

private theorem ec41470_4703_1_600 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) ec41470_4703_1_345 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_386 ec41470_4703_1_345) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_489 p r ec41470_4703_1_386 ec41470_4703_1_345 Bool.false Bool.false (ec41470_4703_1_593 p r)

private theorem ec41470_4703_1_601 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r)) (ec41470_4703_1_110 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4703_1_195 ec41470_4703_1_93) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_483 p r ec41470_4703_1_93 (ec41470_4703_1_110 p) (ec41470_4703_1_404 p) (ec41470_4703_1_596 p r)

private theorem ec41470_4703_1_602 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_4703_1_110 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4703_1_195 ec41470_4703_1_93) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_484 p r ec41470_4703_1_93 (ec41470_4703_1_110 p) (ec41470_4703_1_404 p) (ec41470_4703_1_596 p r)

private theorem ec41470_4703_1_603 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r) ec41470_4703_1_93 (ec41470_4703_1_404 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_480 p r ec41470_4703_1_93 (ec41470_4703_1_110 p) (ec41470_4703_1_404 p) (ec41470_4703_1_596 p r)

private theorem ec41470_4703_1_604 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) ec41470_4703_1_25 ec41470_4703_1_247 → @Eq Real ec41470_4703_1_25 ec41470_4703_1_47 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_264 ec41470_4703_1_247) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_493 p r ec41470_4703_1_47 ec41470_4703_1_25 ec41470_4703_1_264 ec41470_4703_1_247 (ec41470_4703_1_599 p r)

private theorem ec41470_4703_1_605 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) ec41470_4703_1_59 ec41470_4703_1_221 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_4703_1_110 p) ec41470_4703_1_59) (Nat.add ec41470_4703_1_257 ec41470_4703_1_221) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_486 p r (ec41470_4703_1_110 p) ec41470_4703_1_59 ec41470_4703_1_257 ec41470_4703_1_221 (ec41470_4703_1_601 p r)

private theorem ec41470_4703_1_606 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) (ec41470_4703_1_132 p) ec41470_4703_1_240 → @Eq Real (ec41470_4703_1_132 p) (ec41470_4703_1_110 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_255 ec41470_4703_1_240) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_493 p r (ec41470_4703_1_110 p) (ec41470_4703_1_132 p) ec41470_4703_1_255 ec41470_4703_1_240 (ec41470_4703_1_602 p r)

private theorem ec41470_4703_1_607 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r)) ec41470_4703_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4703_1_195 ec41470_4703_1_87) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_483 p r ec41470_4703_1_87 ec41470_4703_1_21 (ec41470_4703_1_396 p) (ec41470_4703_1_603 p r)

private theorem ec41470_4703_1_608 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_4703_1_21) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4703_1_195 ec41470_4703_1_87) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_484 p r ec41470_4703_1_87 ec41470_4703_1_21 (ec41470_4703_1_396 p) (ec41470_4703_1_603 p r)

private theorem ec41470_4703_1_609 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r) ec41470_4703_1_87 (ec41470_4703_1_396 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_480 p r ec41470_4703_1_87 ec41470_4703_1_21 (ec41470_4703_1_396 p) (ec41470_4703_1_603 p r)

private theorem ec41470_4703_1_610 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_433 p r) (Nat.add ec41470_4703_1_156 ec41470_4703_1_271) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_437 p r ec41470_4703_1_156 ec41470_4703_1_271 Bool.true Bool.true (ec41470_4703_1_443 p r ec41470_4703_1_146 Bool.true (nat_lit 463334) (ec41470_4703_1_441 p r OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_4703_1_42 (nat_lit 0) ec41470_4703_1_133 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_4703_1_433 p r)) (ec41470_4703_1_434 p r (nat_lit 1) ec41470_4703_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6511052)) (ec41470_4703_1_522 p r)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (ec41470_4703_1_549 p r)

private theorem ec41470_4703_1_611 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_4703_1_21)) (Nat.mul (nat_lit 10) ec41470_4703_1_249) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_488 p r ec41470_4703_1_21 ec41470_4703_1_249 (nat_lit 10) (ec41470_4703_1_608 p r)

private theorem ec41470_4703_1_612 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_4703_1_25) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4703_1_195 ec41470_4703_1_83) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_484 p r ec41470_4703_1_83 ec41470_4703_1_25 (ec41470_4703_1_382 p) (ec41470_4703_1_609 p r)

private theorem ec41470_4703_1_613 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r)) ec41470_4703_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4703_1_195 ec41470_4703_1_83) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_483 p r ec41470_4703_1_83 ec41470_4703_1_25 (ec41470_4703_1_382 p) (ec41470_4703_1_609 p r)

private theorem ec41470_4703_1_614 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r) ec41470_4703_1_83 (ec41470_4703_1_382 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_480 p r ec41470_4703_1_83 ec41470_4703_1_25 (ec41470_4703_1_382 p) (ec41470_4703_1_609 p r)

private theorem ec41470_4703_1_615 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (ec41470_4703_1_106 p) (ec41470_4703_1_41 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_265 ec41470_4703_1_310) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_594 p r (ec41470_4703_1_483 p r ec41470_4703_1_182 (ec41470_4703_1_41 p r) (ec41470_4703_1_475 p) (ec41470_4703_1_506 p r))

private theorem ec41470_4703_1_616 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_4703_1_25) ec41470_4703_1_246 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_4703_1_45 ec41470_4703_1_25)) (Nat.add ec41470_4703_1_252 ec41470_4703_1_246) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec41470_4703_1_481 p r) ec41470_4703_1_45 ec41470_4703_1_25 ec41470_4703_1_252 ec41470_4703_1_246 (ec41470_4703_1_611 p r)

private theorem ec41470_4703_1_617 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r) ec41470_4703_1_72 (ec41470_4703_1_348 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_480 p r ec41470_4703_1_72 (ec41470_4703_1_132 p) (ec41470_4703_1_348 p) (ec41470_4703_1_614 p r)

private theorem ec41470_4703_1_618 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r)) (ec41470_4703_1_132 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4703_1_195 ec41470_4703_1_72) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_483 p r ec41470_4703_1_72 (ec41470_4703_1_132 p) (ec41470_4703_1_348 p) (ec41470_4703_1_614 p r)

private theorem ec41470_4703_1_619 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_4703_1_132 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4703_1_195 ec41470_4703_1_72) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_484 p r ec41470_4703_1_72 (ec41470_4703_1_132 p) (ec41470_4703_1_348 p) (ec41470_4703_1_614 p r)

private theorem ec41470_4703_1_620 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) (Nat.add ec41470_4703_1_322 ec41470_4703_1_311) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_537 p r (ec41470_4703_1_457 p r ec41470_4703_1_303 Bool.false (nat_lit 188799) (ec41470_4703_1_454 p r ec41470_4703_1_105 ec41470_4703_1_21 ec41470_4703_1_171 ec41470_4703_1_197 (ec41470_4703_1_524 p r) (ec41470_4703_1_513 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)))

private theorem ec41470_4703_1_621 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_4703_1_105) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4703_1_195 ec41470_4703_1_66) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_484 p r ec41470_4703_1_66 ec41470_4703_1_105 (ec41470_4703_1_318 p) (ec41470_4703_1_617 p r)

private theorem ec41470_4703_1_622 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r)) ec41470_4703_1_105 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4703_1_195 ec41470_4703_1_66) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_483 p r ec41470_4703_1_66 ec41470_4703_1_105 (ec41470_4703_1_318 p) (ec41470_4703_1_617 p r)

private theorem ec41470_4703_1_623 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r) ec41470_4703_1_66 (ec41470_4703_1_318 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_480 p r ec41470_4703_1_66 ec41470_4703_1_105 (ec41470_4703_1_318 p) (ec41470_4703_1_617 p r)

private theorem ec41470_4703_1_624 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_433 p r) (Nat.add ec41470_4703_1_260 ec41470_4703_1_305) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_560 p r (ec41470_4703_1_443 p r ec41470_4703_1_297 Bool.false (nat_lit 127) (ec41470_4703_1_439 p r (ec41470_4703_1_129 p) (ec41470_4703_1_38 p r) ec41470_4703_1_153 ec41470_4703_1_218 (ec41470_4703_1_431 p r ec41470_4703_1_37 (ec41470_4703_1_129 p) ec41470_4703_1_245 (ec41470_4703_1_519 p r)) (ec41470_4703_1_434 p r ec41470_4703_1_107 (ec41470_4703_1_38 p r) (ec41470_4703_1_418 p) (ec41470_4703_1_436 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec41470_4703_1_113 p) (ec41470_4703_1_14 p r) (ec41470_4703_1_22 p r) (ec41470_4703_1_503 p))))

private theorem ec41470_4703_1_625 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) (ec41470_4703_1_23 p) ec41470_4703_1_269 → @LE.le Real Real.instLE (ec41470_4703_1_132 p) (ec41470_4703_1_23 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_239 ec41470_4703_1_269) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_487 p r (ec41470_4703_1_132 p) (ec41470_4703_1_23 p) ec41470_4703_1_239 ec41470_4703_1_269 (ec41470_4703_1_619 p r)

private theorem ec41470_4703_1_626 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_433 p r) (Nat.add ec41470_4703_1_272 ec41470_4703_1_353) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_437 p r ec41470_4703_1_272 ec41470_4703_1_353 Bool.false Bool.false (ec41470_4703_1_443 p r ec41470_4703_1_266 Bool.false (nat_lit 20223) (ec41470_4703_1_442 p r ec41470_4703_1_18 ec41470_4703_1_187 ec41470_4703_1_170 ec41470_4703_1_142 (ec41470_4703_1_431 p r ec41470_4703_1_69 ec41470_4703_1_18 (ec41470_4703_1_368 p) (ec41470_4703_1_509 p r)) (ec41470_4703_1_434 p r ec41470_4703_1_11 ec41470_4703_1_187 ec41470_4703_1_68 (ec41470_4703_1_520 p r)) ec41470_4703_1_285)) (ec41470_4703_1_544 p r)

private theorem ec41470_4703_1_627 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_4703_1_131 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec41470_4703_1_54 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_290 ec41470_4703_1_294) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_562 p r (ec41470_4703_1_483 p r ec41470_4703_1_158 (ec41470_4703_1_131 p) (ec41470_4703_1_468 p) (ec41470_4703_1_530 p r))

private theorem ec41470_4703_1_628 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_290 ec41470_4703_1_294) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_627 p r (ec41470_4703_1_50 p ec41470_4703_1_40 ((by decide +kernel))).2.2.1

private theorem ec41470_4703_1_629 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec41470_4703_1_105)) (Nat.mul (nat_lit 594) ec41470_4703_1_235) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_488 p r ec41470_4703_1_105 ec41470_4703_1_235 (nat_lit 594) (ec41470_4703_1_621 p r)

private theorem ec41470_4703_1_630 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec41470_4703_1_105) (Nat.mul (nat_lit 100) ec41470_4703_1_236) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_485 p r ec41470_4703_1_105 ec41470_4703_1_236 (nat_lit 100) (ec41470_4703_1_622 p r)

private theorem ec41470_4703_1_631 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r)) (ec41470_4703_1_111 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4703_1_195 ec41470_4703_1_51) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_483 p r ec41470_4703_1_51 (ec41470_4703_1_111 p) (ec41470_4703_1_237 p) (ec41470_4703_1_623 p r)

private theorem ec41470_4703_1_632 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r) ec41470_4703_1_51 (ec41470_4703_1_237 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_480 p r ec41470_4703_1_51 (ec41470_4703_1_111 p) (ec41470_4703_1_237 p) (ec41470_4703_1_623 p r)

private theorem ec41470_4703_1_633 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_4703_1_111 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4703_1_195 ec41470_4703_1_51) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_484 p r ec41470_4703_1_51 (ec41470_4703_1_111 p) (ec41470_4703_1_237 p) (ec41470_4703_1_623 p r)

private theorem ec41470_4703_1_634 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) ec41470_4703_1_21 ec41470_4703_1_248 → @Eq Real ec41470_4703_1_21 ec41470_4703_1_105 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_235 ec41470_4703_1_248) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_493 p r ec41470_4703_1_105 ec41470_4703_1_21 ec41470_4703_1_235 ec41470_4703_1_248 (ec41470_4703_1_621 p r)

private theorem ec41470_4703_1_635 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.mul (Nat.succ (nat_lit 3865470566399999999)) ec41470_4703_1_377) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_491 p r ec41470_4703_1_377 Bool.false (nat_lit 3865470566399999999) (ec41470_4703_1_628 p r)

private theorem ec41470_4703_1_636 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r)) ec41470_4703_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4703_1_195 ec41470_4703_1_27) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_483 p r ec41470_4703_1_27 ec41470_4703_1_18 (ec41470_4703_1_196 p) (ec41470_4703_1_632 p r)

private theorem ec41470_4703_1_637 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r) ec41470_4703_1_27 (ec41470_4703_1_196 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_480 p r ec41470_4703_1_27 ec41470_4703_1_18 (ec41470_4703_1_196 p) (ec41470_4703_1_632 p r)

private theorem ec41470_4703_1_638 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_4703_1_18) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4703_1_195 ec41470_4703_1_27) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_484 p r ec41470_4703_1_27 ec41470_4703_1_18 (ec41470_4703_1_196 p) (ec41470_4703_1_632 p r)

private theorem ec41470_4703_1_639 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) ec41470_4703_1_59 ec41470_4703_1_221 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_4703_1_111 p) ec41470_4703_1_59) (Nat.add ec41470_4703_1_233 ec41470_4703_1_221) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_486 p r (ec41470_4703_1_111 p) ec41470_4703_1_59 ec41470_4703_1_233 ec41470_4703_1_221 (ec41470_4703_1_631 p r)

private theorem ec41470_4703_1_640 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) ec41470_4703_1_43 ec41470_4703_1_263 → @LE.le Real Real.instLE ec41470_4703_1_119 ec41470_4703_1_43 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_242 ec41470_4703_1_263) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_487 p r ec41470_4703_1_119 ec41470_4703_1_43 ec41470_4703_1_242 ec41470_4703_1_263 (ec41470_4703_1_629 p r)

private theorem ec41470_4703_1_641 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) (ec41470_4703_1_137 p) ec41470_4703_1_214 → @Eq Real (ec41470_4703_1_137 p) (ec41470_4703_1_111 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_230 ec41470_4703_1_214) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_493 p r (ec41470_4703_1_111 p) (ec41470_4703_1_137 p) ec41470_4703_1_230 ec41470_4703_1_214 (ec41470_4703_1_633 p r)

private theorem ec41470_4703_1_642 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) (Nat.add ec41470_4703_1_162 ec41470_4703_1_284) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_453 p r ec41470_4703_1_162 ec41470_4703_1_284 Bool.true Bool.true (ec41470_4703_1_457 p r ec41470_4703_1_148 Bool.true (nat_lit 437666) (ec41470_4703_1_459 p r OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_4703_1_42 (nat_lit 0) ec41470_4703_1_141 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_4703_1_450 p r)) (ec41470_4703_1_448 p r (nat_lit 1) ec41470_4703_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8921468)) (ec41470_4703_1_529 p r)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (ec41470_4703_1_580 p r)

private theorem ec41470_4703_1_643 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r)) (ec41470_4703_1_137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4703_1_195 ec41470_4703_1_3) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_483 p r ec41470_4703_1_3 (ec41470_4703_1_137 p) ec41470_4703_1_71 (ec41470_4703_1_637 p r)

private theorem ec41470_4703_1_644 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r) ec41470_4703_1_3 ec41470_4703_1_71 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_480 p r ec41470_4703_1_3 (ec41470_4703_1_137 p) ec41470_4703_1_71 (ec41470_4703_1_637 p r)

private theorem ec41470_4703_1_645 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_4703_1_137 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4703_1_195 ec41470_4703_1_3) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_484 p r ec41470_4703_1_3 (ec41470_4703_1_137 p) ec41470_4703_1_71 (ec41470_4703_1_637 p r)

private theorem ec41470_4703_1_646 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) ec41470_4703_1_187 ec41470_4703_1_275 → @Eq Real ec41470_4703_1_187 ec41470_4703_1_18 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_225 ec41470_4703_1_275) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_493 p r ec41470_4703_1_18 ec41470_4703_1_187 ec41470_4703_1_225 ec41470_4703_1_275 (ec41470_4703_1_638 p r)

private theorem ec41470_4703_1_647 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) ec41470_4703_1_424 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_379 ec41470_4703_1_424) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_489 p r ec41470_4703_1_379 ec41470_4703_1_424 Bool.false Bool.false (ec41470_4703_1_635 p r)

private theorem ec41470_4703_1_648 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE ec41470_4703_1_187 (ec41470_4703_1_54 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_276 ec41470_4703_1_283) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_566 p r (ec41470_4703_1_548 p r)

private theorem ec41470_4703_1_649 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_4703_1_42) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4703_1_195 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_484 p r (nat_lit 1) ec41470_4703_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 371626099369597994080924)) (ec41470_4703_1_644 p r)

private theorem ec41470_4703_1_650 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r)) ec41470_4703_1_42 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4703_1_195 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_483 p r (nat_lit 1) ec41470_4703_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 371626099369597994080924)) (ec41470_4703_1_644 p r)

private theorem ec41470_4703_1_651 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) (ec41470_4703_1_52 p) ec41470_4703_1_304 → @LE.le Real Real.instLE (ec41470_4703_1_137 p) (ec41470_4703_1_52 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_222 ec41470_4703_1_304) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_487 p r (ec41470_4703_1_137 p) (ec41470_4703_1_52 p) ec41470_4703_1_222 ec41470_4703_1_304 (ec41470_4703_1_645 p r)

private theorem ec41470_4703_1_652 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) (Nat.add ec41470_4703_1_327 ec41470_4703_1_274) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_453 p r ec41470_4703_1_327 ec41470_4703_1_274 Bool.false Bool.false (ec41470_4703_1_457 p r ec41470_4703_1_324 Bool.false (nat_lit 19199) (ec41470_4703_1_454 p r ec41470_4703_1_47 ec41470_4703_1_25 ec41470_4703_1_212 ec41470_4703_1_188 (ec41470_4703_1_458 p r ec41470_4703_1_19 ec41470_4703_1_205 (nat_lit 10) (ec41470_4703_1_452 p r ec41470_4703_1_94 ec41470_4703_1_19 (ec41470_4703_1_402 p) (ec41470_4703_1_507 p r))) (ec41470_4703_1_448 p r ec41470_4703_1_81 ec41470_4703_1_25 (ec41470_4703_1_380 p) (ec41470_4703_1_512 p r)) ec41470_4703_1_58)) (ec41470_4703_1_590 p r)

private theorem ec41470_4703_1_653 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_4703_1_104 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec41470_4703_1_23 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_288 ec41470_4703_1_280) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_543 p r (ec41470_4703_1_578 p r)

private theorem ec41470_4703_1_654 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_288 ec41470_4703_1_280) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_653 p r (ec41470_4703_1_79 p).2.1

private theorem ec41470_4703_1_655 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec41470_4703_1_42)) (Nat.mul (nat_lit 69) ec41470_4703_1_203) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_488 p r ec41470_4703_1_42 ec41470_4703_1_203 (nat_lit 69) (ec41470_4703_1_649 p r)

private theorem ec41470_4703_1_656 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec41470_4703_1_42) (Nat.mul (nat_lit 1048576) ec41470_4703_1_202) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_485 p r ec41470_4703_1_42 ec41470_4703_1_202 (nat_lit 1048576) (ec41470_4703_1_650 p r)

private theorem ec41470_4703_1_657 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) ec41470_4703_1_406 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) (Nat.add ec41470_4703_1_383 ec41470_4703_1_406) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_453 p r ec41470_4703_1_383 ec41470_4703_1_406 Bool.false Bool.true (ec41470_4703_1_652 p r)

private theorem ec41470_4703_1_658 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_433 p r) (Nat.add ec41470_4703_1_273 ec41470_4703_1_385) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_545 p r (ec41470_4703_1_589 p r)

private theorem ec41470_4703_1_659 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_276 ec41470_4703_1_283) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_648 p r (ec41470_4703_1_501 p)

private theorem ec41470_4703_1_660 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_4703_1_42 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add (nat_lit 0) ec41470_4703_1_202) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_490 p r OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_4703_1_42 (nat_lit 0) ec41470_4703_1_202 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_4703_1_481 p r)) (ec41470_4703_1_650 p r)

private theorem ec41470_4703_1_661 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add (nat_lit 0) ec41470_4703_1_202) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_660 p r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

private theorem ec41470_4703_1_662 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.mul (Nat.succ (nat_lit 99)) ec41470_4703_1_372) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_491 p r ec41470_4703_1_372 Bool.false (nat_lit 99) (ec41470_4703_1_654 p r)

private theorem ec41470_4703_1_663 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) ec41470_4703_1_120 ec41470_4703_1_241 → @LT.lt Real Real.instLT ec41470_4703_1_57 ec41470_4703_1_120 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_213 ec41470_4703_1_241) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_490 p r ec41470_4703_1_57 ec41470_4703_1_120 ec41470_4703_1_213 ec41470_4703_1_241 (ec41470_4703_1_655 p r)

private theorem ec41470_4703_1_664 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.mul (Nat.succ (nat_lit 1159641169919999999999)) ec41470_4703_1_371) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_491 p r ec41470_4703_1_371 Bool.false (nat_lit 1159641169919999999999) (ec41470_4703_1_659 p r)

private theorem ec41470_4703_1_665 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.mul (Nat.succ (nat_lit 26505712867643228159930)) ec41470_4703_1_217) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_491 p r ec41470_4703_1_217 Bool.true (nat_lit 26505712867643228159930) (ec41470_4703_1_661 p r)

private theorem ec41470_4703_1_666 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_433 p r) (Nat.add ec41470_4703_1_321 ec41470_4703_1_374) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_437 p r ec41470_4703_1_321 ec41470_4703_1_374 Bool.false Bool.false (ec41470_4703_1_443 p r ec41470_4703_1_314 Bool.false (nat_lit 20223) (ec41470_4703_1_442 p r ec41470_4703_1_47 ec41470_4703_1_25 ec41470_4703_1_206 ec41470_4703_1_181 (ec41470_4703_1_438 p r ec41470_4703_1_19 ec41470_4703_1_199 (nat_lit 10) (ec41470_4703_1_431 p r ec41470_4703_1_92 ec41470_4703_1_19 (ec41470_4703_1_401 p) (ec41470_4703_1_498 p r))) (ec41470_4703_1_434 p r ec41470_4703_1_82 ec41470_4703_1_25 (ec41470_4703_1_381 p) (ec41470_4703_1_508 p r)) ec41470_4703_1_58)) (ec41470_4703_1_624 p r)

private theorem ec41470_4703_1_667 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) (Nat.add ec41470_4703_1_286 ec41470_4703_1_363) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_567 p r (ec41470_4703_1_588 p r)

private theorem ec41470_4703_1_668 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_4703_1_104 p) ec41470_4703_1_21) (Nat.add ec41470_4703_1_289 ec41470_4703_1_248) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_542 p r (ec41470_4703_1_607 p r)

private theorem ec41470_4703_1_669 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_433 p r) (Nat.add ec41470_4703_1_317 ec41470_4703_1_399) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_437 p r ec41470_4703_1_317 ec41470_4703_1_399 Bool.false Bool.false (ec41470_4703_1_443 p r ec41470_4703_1_309 Bool.false (nat_lit 789) (ec41470_4703_1_439 p r ec41470_4703_1_119 ec41470_4703_1_43 ec41470_4703_1_172 ec41470_4703_1_204 (ec41470_4703_1_438 p r ec41470_4703_1_105 ec41470_4703_1_166 (nat_lit 594) (ec41470_4703_1_515 p r)) (ec41470_4703_1_440 p r ec41470_4703_1_19 ec41470_4703_1_198 (nat_lit 256) (ec41470_4703_1_434 p r ec41470_4703_1_92 ec41470_4703_1_19 (ec41470_4703_1_401 p) (ec41470_4703_1_498 p r))) ec41470_4703_1_80)) (ec41470_4703_1_626 p r)

private theorem ec41470_4703_1_670 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_4703_1_106 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec41470_4703_1_23 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_281 ec41470_4703_1_267) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_592 p r (ec41470_4703_1_583 p r)

private theorem ec41470_4703_1_671 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_281 ec41470_4703_1_267) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_670 p r (ec41470_4703_1_78 p).2.1

private theorem ec41470_4703_1_672 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_433 p r) ec41470_4703_1_413 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_433 p r) (Nat.add ec41470_4703_1_423 ec41470_4703_1_413) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_437 p r ec41470_4703_1_423 ec41470_4703_1_413 Bool.false Bool.false (ec41470_4703_1_669 p r)

private theorem ec41470_4703_1_673 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (ec41470_4703_1_137 p) (ec41470_4703_1_52 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_222 ec41470_4703_1_304) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_651 p r (ec41470_4703_1_483 p r ec41470_4703_1_176 (ec41470_4703_1_52 p) (ec41470_4703_1_473 p) (ec41470_4703_1_516 p r))

private theorem ec41470_4703_1_674 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_222 ec41470_4703_1_304) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_673 p r (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec41470_4703_1_116 p) (ec41470_4703_1_35 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1 (ec41470_4703_1_123 p).1)

private theorem ec41470_4703_1_675 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.mul (Nat.succ (nat_lit 99)) ec41470_4703_1_367) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_491 p r ec41470_4703_1_367 Bool.false (nat_lit 99) (ec41470_4703_1_671 p r)

private theorem ec41470_4703_1_676 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.mul (Nat.succ (nat_lit 58982399999999)) ec41470_4703_1_362) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_491 p r ec41470_4703_1_362 Bool.false (nat_lit 58982399999999) (ec41470_4703_1_674 p r)

private theorem ec41470_4703_1_677 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) ec41470_4703_1_375 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_370 ec41470_4703_1_375) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_489 p r ec41470_4703_1_370 ec41470_4703_1_375 Bool.false Bool.false (ec41470_4703_1_675 p r)

private theorem ec41470_4703_1_678 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_4703_1_224 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_4703_1_104 p) ec41470_4703_1_21) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_315 ec41470_4703_1_366) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_492 p r (ec41470_4703_1_224 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_4703_1_104 p) ec41470_4703_1_21) ec41470_4703_1_315 ec41470_4703_1_366 (ec41470_4703_1_484 p r ec41470_4703_1_191 (ec41470_4703_1_224 p) (ec41470_4703_1_477 p r) (ec41470_4703_1_482 p r)) (ec41470_4703_1_668 p r)

private theorem ec41470_4703_1_679 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) ec41470_4703_1_429 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_365 ec41470_4703_1_429) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_489 p r ec41470_4703_1_365 ec41470_4703_1_429 Bool.false Bool.true (ec41470_4703_1_676 p r)

private theorem ec41470_4703_1_680 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_315 ec41470_4703_1_366) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_678 p r ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_4703_1_220 p) (ec41470_4703_1_100 p) Bool.false (nat_lit 2) (nat_lit 1) (ec41470_4703_1_103 (ec41470_4703_1_100 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 2))) ((by decide +kernel))).1 ((ec41470_4703_1_79 p).1 (ec41470_4703_1_243 p)))

private theorem ec41470_4703_1_681 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.mul (Nat.succ (nat_lit 99)) ec41470_4703_1_407) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_491 p r ec41470_4703_1_407 Bool.false (nat_lit 99) (ec41470_4703_1_680 p r)

private theorem ec41470_4703_1_682 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (ec41470_4703_1_132 p) (ec41470_4703_1_23 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_239 ec41470_4703_1_269) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_625 p r (ec41470_4703_1_570 p r)

private theorem ec41470_4703_1_683 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_239 ec41470_4703_1_269) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_682 p r (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec41470_4703_1_118 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec41470_4703_1_16 p) (ec41470_4703_1_124 p))

private theorem ec41470_4703_1_684 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) ec41470_4703_1_228 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_410 ec41470_4703_1_228) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_489 p r ec41470_4703_1_410 ec41470_4703_1_228 Bool.false Bool.true (ec41470_4703_1_681 p r)

private theorem ec41470_4703_1_685 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) (Nat.add ec41470_4703_1_287 ec41470_4703_1_390) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_575 p r (ec41470_4703_1_620 p r)

private theorem ec41470_4703_1_686 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.mul (Nat.succ (nat_lit 89999)) ec41470_4703_1_356) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_491 p r ec41470_4703_1_356 Bool.false (nat_lit 89999) (ec41470_4703_1_683 p r)

private theorem ec41470_4703_1_687 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_4703_1_187 ec41470_4703_1_18 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_225 ec41470_4703_1_275) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_646 p r (ec41470_4703_1_556 p r)

private theorem ec41470_4703_1_688 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_225 ec41470_4703_1_275) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_687 p r ec41470_4703_1_285

private theorem ec41470_4703_1_689 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_4703_1_25 ec41470_4703_1_47 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_264 ec41470_4703_1_247) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_604 p r (ec41470_4703_1_613 p r)

private theorem ec41470_4703_1_690 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_264 ec41470_4703_1_247) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_689 p r ec41470_4703_1_58

private theorem ec41470_4703_1_691 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) ec41470_4703_1_397 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_360 ec41470_4703_1_397) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_489 p r ec41470_4703_1_360 ec41470_4703_1_397 Bool.false Bool.true (ec41470_4703_1_686 p r)

private theorem ec41470_4703_1_692 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.mul (Nat.succ (nat_lit 1159641169919999999999)) ec41470_4703_1_349) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_491 p r ec41470_4703_1_349 Bool.false (nat_lit 1159641169919999999999) (ec41470_4703_1_688 p r)

private theorem ec41470_4703_1_693 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.mul (Nat.succ (nat_lit 1159641169919999999999)) ec41470_4703_1_355) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_491 p r ec41470_4703_1_355 Bool.false (nat_lit 1159641169919999999999) (ec41470_4703_1_690 p r)

private theorem ec41470_4703_1_694 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_4703_1_132 p) (ec41470_4703_1_110 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_255 ec41470_4703_1_240) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_606 p r (ec41470_4703_1_618 p r)

private theorem ec41470_4703_1_695 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_255 ec41470_4703_1_240) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_694 p r (ec41470_4703_1_121 p).2

private theorem ec41470_4703_1_696 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) ec41470_4703_1_373 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_359 ec41470_4703_1_373) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_489 p r ec41470_4703_1_359 ec41470_4703_1_373 Bool.false Bool.false (ec41470_4703_1_693 p r)

private theorem ec41470_4703_1_697 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_4703_1_45 ec41470_4703_1_25)) (Nat.add ec41470_4703_1_252 ec41470_4703_1_246) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_616 p r (ec41470_4703_1_612 p r)

private theorem ec41470_4703_1_698 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.mul (Nat.succ (nat_lit 89999)) ec41470_4703_1_346) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_491 p r ec41470_4703_1_346 Bool.false (nat_lit 89999) (ec41470_4703_1_695 p r)

private theorem ec41470_4703_1_699 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) (Nat.add ec41470_4703_1_364 ec41470_4703_1_342) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_591 p r (ec41470_4703_1_642 p r)

private theorem ec41470_4703_1_700 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE ec41470_4703_1_119 ec41470_4703_1_43 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_242 ec41470_4703_1_263) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_640 p r (ec41470_4703_1_598 p r)

private theorem ec41470_4703_1_701 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) (Nat.add ec41470_4703_1_326 ec41470_4703_1_405) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_550 p r (ec41470_4703_1_667 p r)

private theorem ec41470_4703_1_702 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_242 ec41470_4703_1_263) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_700 p r ec41470_4703_1_80

private theorem ec41470_4703_1_703 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) ec41470_4703_1_18 ec41470_4703_1_223 → @Eq Real ec41470_4703_1_18 ec41470_4703_1_67 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_347 ec41470_4703_1_223) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_493 p r ec41470_4703_1_67 ec41470_4703_1_18 ec41470_4703_1_347 ec41470_4703_1_223 (ec41470_4703_1_697 p r)

private theorem ec41470_4703_1_704 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_4703_1_21 ec41470_4703_1_105 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_235 ec41470_4703_1_248) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_634 p r (ec41470_4703_1_607 p r)

private theorem ec41470_4703_1_705 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_235 ec41470_4703_1_248) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_704 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec41470_4703_1_706 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) ec41470_4703_1_416 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) (Nat.add ec41470_4703_1_414 ec41470_4703_1_416) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_453 p r ec41470_4703_1_414 ec41470_4703_1_416 Bool.true Bool.false (ec41470_4703_1_699 p r)

private theorem ec41470_4703_1_707 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.mul (Nat.succ (nat_lit 45298483199999999999)) ec41470_4703_1_352) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_491 p r ec41470_4703_1_352 Bool.false (nat_lit 45298483199999999999) (ec41470_4703_1_702 p r)

private theorem ec41470_4703_1_708 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) ec41470_4703_1_446 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) (Nat.add ec41470_4703_1_426 ec41470_4703_1_446) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_453 p r ec41470_4703_1_426 ec41470_4703_1_446 Bool.false Bool.true (ec41470_4703_1_701 p r)

private theorem ec41470_4703_1_709 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.mul (Nat.succ (nat_lit 11596411699199999999899)) ec41470_4703_1_344) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_491 p r ec41470_4703_1_344 Bool.false (nat_lit 11596411699199999999899) (ec41470_4703_1_705 p r)

private theorem ec41470_4703_1_710 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) ec41470_4703_1_354 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_357 ec41470_4703_1_354) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_489 p r ec41470_4703_1_357 ec41470_4703_1_354 Bool.false Bool.false (ec41470_4703_1_707 p r)

private theorem ec41470_4703_1_711 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_4703_1_110 p) ec41470_4703_1_59) (Nat.add ec41470_4703_1_257 ec41470_4703_1_221) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_605 p r (ec41470_4703_1_656 p r)

private theorem ec41470_4703_1_712 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_4703_1_137 p) (ec41470_4703_1_111 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_230 ec41470_4703_1_214) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_641 p r (ec41470_4703_1_643 p r)

private theorem ec41470_4703_1_713 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_230 ec41470_4703_1_214) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_712 p r (ec41470_4703_1_123 p).2

private theorem ec41470_4703_1_714 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.mul (Nat.succ (nat_lit 58982399999999)) ec41470_4703_1_331) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_491 p r ec41470_4703_1_331 Bool.false (nat_lit 58982399999999) (ec41470_4703_1_713 p r)

private theorem ec41470_4703_1_715 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT ec41470_4703_1_57 ec41470_4703_1_120 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_213 ec41470_4703_1_241) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_663 p r (ec41470_4703_1_630 p r)

private theorem ec41470_4703_1_716 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_213 ec41470_4703_1_241) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_715 p r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1

private theorem ec41470_4703_1_717 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_4703_1_481 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_4703_1_111 p) ec41470_4703_1_59) (Nat.add ec41470_4703_1_233 ec41470_4703_1_221) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_639 p r (ec41470_4703_1_656 p r)

private theorem ec41470_4703_1_718 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) ec41470_4703_1_351 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_336 ec41470_4703_1_351) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_489 p r ec41470_4703_1_336 ec41470_4703_1_351 Bool.false Bool.false (ec41470_4703_1_714 p r)

private theorem ec41470_4703_1_719 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.mul (Nat.succ (nat_lit 385037107199999999998)) ec41470_4703_1_337) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_491 p r ec41470_4703_1_337 Bool.true (nat_lit 385037107199999999998) (ec41470_4703_1_716 p r)

private theorem ec41470_4703_1_720 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) ec41470_4703_1_411 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_341 ec41470_4703_1_411) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_489 p r ec41470_4703_1_341 ec41470_4703_1_411 Bool.true Bool.false (ec41470_4703_1_719 p r)

private theorem ec41470_4703_1_721 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_4703_1_127 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_4703_1_110 p) ec41470_4703_1_59) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_302 ec41470_4703_1_343) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_490 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_4703_1_127 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_4703_1_110 p) ec41470_4703_1_59) ec41470_4703_1_302 ec41470_4703_1_343 (ec41470_4703_1_488 p r (ec41470_4703_1_127 p) ec41470_4703_1_295 (nat_lit 65536) (ec41470_4703_1_484 p r ec41470_4703_1_168 (ec41470_4703_1_127 p) (ec41470_4703_1_471 p) (ec41470_4703_1_525 p r))) (ec41470_4703_1_711 p r)

private theorem ec41470_4703_1_722 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_302 ec41470_4703_1_343) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_721 p r ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec41470_4703_1_110 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec41470_4703_1_35 p) ec41470_4703_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 5000))).1)

private theorem ec41470_4703_1_723 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.mul (Nat.succ (nat_lit 89999)) ec41470_4703_1_398) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_491 p r ec41470_4703_1_398 Bool.true (nat_lit 89999) (ec41470_4703_1_722 p r)

private theorem ec41470_4703_1_724 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) ec41470_4703_1_432 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_400 ec41470_4703_1_432) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_489 p r ec41470_4703_1_400 ec41470_4703_1_432 Bool.true Bool.true (ec41470_4703_1_723 p r)

private theorem ec41470_4703_1_725 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_386 ec41470_4703_1_345) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_600 p r (ec41470_4703_1_709 p r)

private theorem ec41470_4703_1_726 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_433 p r) (Nat.add ec41470_4703_1_423 ec41470_4703_1_413) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_672 p r (ec41470_4703_1_666 p r)

private theorem ec41470_4703_1_727 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_370 ec41470_4703_1_375) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_677 p r (ec41470_4703_1_662 p r)

private theorem ec41470_4703_1_728 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_4703_1_131 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_4703_1_111 p) ec41470_4703_1_59) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_298 ec41470_4703_1_332) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_536 p r (ec41470_4703_1_717 p r)

private theorem ec41470_4703_1_729 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_298 ec41470_4703_1_332) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_728 p r ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec41470_4703_1_111 p)).2.1 (ec41470_4703_1_48 p ec41470_4703_1_40 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 150))).1)

private theorem ec41470_4703_1_730 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.mul (Nat.succ (nat_lit 58982399999999)) ec41470_4703_1_395) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_491 p r ec41470_4703_1_395 Bool.true (nat_lit 58982399999999) (ec41470_4703_1_729 p r)

private theorem ec41470_4703_1_731 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) ec41470_4703_1_463 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_425 ec41470_4703_1_463) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_489 p r ec41470_4703_1_425 ec41470_4703_1_463 Bool.false Bool.false (ec41470_4703_1_727 p r)

private theorem ec41470_4703_1_732 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_410 ec41470_4703_1_228) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_684 p r (ec41470_4703_1_665 p r)

private theorem ec41470_4703_1_733 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_4703_1_18 ec41470_4703_1_67 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_347 ec41470_4703_1_223) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_703 p r (ec41470_4703_1_636 p r)

private theorem ec41470_4703_1_734 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_347 ec41470_4703_1_223) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_733 p r ec41470_4703_1_75

private theorem ec41470_4703_1_735 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) ec41470_4703_1_444 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_422 ec41470_4703_1_444) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_489 p r ec41470_4703_1_422 ec41470_4703_1_444 Bool.true Bool.true (ec41470_4703_1_732 p r)

private theorem ec41470_4703_1_736 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.mul (Nat.succ (nat_lit 1159641169919999999999)) ec41470_4703_1_388) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_491 p r ec41470_4703_1_388 Bool.false (nat_lit 1159641169919999999999) (ec41470_4703_1_734 p r)

private theorem ec41470_4703_1_737 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) ec41470_4703_1_421 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_391 ec41470_4703_1_421) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_489 p r ec41470_4703_1_391 ec41470_4703_1_421 Bool.false Bool.false (ec41470_4703_1_736 p r)

private theorem ec41470_4703_1_738 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_359 ec41470_4703_1_373) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_696 p r (ec41470_4703_1_664 p r)

private theorem ec41470_4703_1_739 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) (Nat.add ec41470_4703_1_414 ec41470_4703_1_416) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_706 p r (ec41470_4703_1_685 p r)

private theorem ec41470_4703_1_740 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) ec41470_4703_1_474 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) (Nat.add ec41470_4703_1_467 ec41470_4703_1_474) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_453 p r ec41470_4703_1_467 ec41470_4703_1_474 Bool.true Bool.true (ec41470_4703_1_739 p r)

private theorem ec41470_4703_1_741 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_357 ec41470_4703_1_354) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_710 p r (ec41470_4703_1_692 p r)

private theorem ec41470_4703_1_742 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) ec41470_4703_1_465 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_417 ec41470_4703_1_465) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_489 p r ec41470_4703_1_417 ec41470_4703_1_465 Bool.false Bool.false (ec41470_4703_1_741 p r)

private theorem ec41470_4703_1_743 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_379 ec41470_4703_1_424) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_647 p r (ec41470_4703_1_725 p r)

private theorem ec41470_4703_1_744 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_336 ec41470_4703_1_351) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_718 p r (ec41470_4703_1_698 p r)

private theorem ec41470_4703_1_745 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_360 ec41470_4703_1_397) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_691 p r (ec41470_4703_1_730 p r)

private theorem ec41470_4703_1_746 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_433 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_433 p r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_433 p r) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_437 p r

private theorem ec41470_4703_1_749 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), Not (ec41470_4703_1_13 (ec41470_4703_1_114 p) (ec41470_4703_1_14 p r)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (h : Not (ec41470_4703_1_13 (ec41470_4703_1_114 p) (ec41470_4703_1_14 p r))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 6511052) ec41470_4703_1_122 (ec41470_4703_1_428 p r) (Nat.add ec41470_4703_1_462 ec41470_4703_1_469) (ec41470_4703_1_746 p r ec41470_4703_1_462 ec41470_4703_1_469 Bool.true Bool.false (ec41470_4703_1_746 p r ec41470_4703_1_403 ec41470_4703_1_412 Bool.true Bool.false (ec41470_4703_1_746 p r ec41470_4703_1_329 ec41470_4703_1_335 Bool.true Bool.true (ec41470_4703_1_443 p r ec41470_4703_1_328 Bool.true (nat_lit 127) (ec41470_4703_1_441 p r (ec41470_4703_1_748 p r) (ec41470_4703_1_126 p) ec41470_4703_1_215 ec41470_4703_1_208 (ec41470_4703_1_431 p r ec41470_4703_1_107 (ec41470_4703_1_748 p r) (ec41470_4703_1_418 p) (ec41470_4703_1_436 p r)) (ec41470_4703_1_434 p r ec41470_4703_1_98 (ec41470_4703_1_126 p) (ec41470_4703_1_409 p) (ec41470_4703_1_494 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec41470_4703_1_747 p r) (ec41470_4703_1_114 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec41470_4703_1_114 p) (ec41470_4703_1_747 p r) h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_4703_1_113 p) (ec41470_4703_1_747 p r) (ec41470_4703_1_503 p) (ec41470_4703_1_22 p r))))) (ec41470_4703_1_610 p r)) (ec41470_4703_1_658 p r)) (ec41470_4703_1_726 p r)) ((by decide +kernel))

private theorem ec41470_4703_1_750 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), ec41470_4703_1_13 (ec41470_4703_1_114 p) (ec41470_4703_1_14 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @Classical.byContradiction (ec41470_4703_1_13 (ec41470_4703_1_114 p) (ec41470_4703_1_14 p r)) (ec41470_4703_1_749 p r)

private theorem ec41470_4703_1_751 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (ec41470_4703_1_13 (ec41470_4703_1_14 p r) (ec41470_4703_1_112 p)) (ec41470_4703_1_13 (ec41470_4703_1_10 p r) (ec41470_4703_1_101 p)) → And (ec41470_4703_1_13 (ec41470_4703_1_114 p) (ec41470_4703_1_14 p r)) (And (ec41470_4703_1_13 (ec41470_4703_1_14 p r) (ec41470_4703_1_112 p)) (ec41470_4703_1_13 (ec41470_4703_1_10 p r) (ec41470_4703_1_101 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @And.intro (ec41470_4703_1_13 (ec41470_4703_1_114 p) (ec41470_4703_1_14 p r)) (And (ec41470_4703_1_13 (ec41470_4703_1_14 p r) (ec41470_4703_1_112 p)) (ec41470_4703_1_13 (ec41470_4703_1_10 p r) (ec41470_4703_1_101 p))) (ec41470_4703_1_750 p r)

private theorem ec41470_4703_1_752 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_365 ec41470_4703_1_429) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_679 p r (ec41470_4703_1_745 p r)

private theorem ec41470_4703_1_753 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_391 ec41470_4703_1_421) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_737 p r (ec41470_4703_1_738 p r)

private theorem ec41470_4703_1_754 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) ec41470_4703_1_470 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_464 ec41470_4703_1_470) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_489 p r ec41470_4703_1_464 ec41470_4703_1_470 Bool.true Bool.true (ec41470_4703_1_752 p r)

private theorem ec41470_4703_1_755 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_341 ec41470_4703_1_411) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_720 p r (ec41470_4703_1_744 p r)

private theorem ec41470_4703_1_756 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_425 ec41470_4703_1_463) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_731 p r (ec41470_4703_1_743 p r)

private theorem ec41470_4703_1_757 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8921468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_4703_1_135 (ec41470_4703_1_447 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8921468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8921468) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8921468) ec41470_4703_1_135 (ec41470_4703_1_447 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4703_1_135 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_452 p r

private theorem ec41470_4703_1_758 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_4703_1_135 (ec41470_4703_1_447 p r) ec41470_4703_1_115 (ec41470_4703_1_427 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_496 p r

private theorem ec41470_4703_1_761 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_450 p r) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_457 p r

private theorem ec41470_4703_1_762 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8921468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_4703_1_135 (ec41470_4703_1_447 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8921468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8921468) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8921468) ec41470_4703_1_135 (ec41470_4703_1_447 p r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4703_1_135 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_448 p r

private theorem ec41470_4703_1_763 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), Not (ec41470_4703_1_13 (ec41470_4703_1_14 p r) (ec41470_4703_1_112 p)) → @LT.lt Real Real.instLT (ec41470_4703_1_112 p) (ec41470_4703_1_759 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (h : Not (ec41470_4703_1_13 (ec41470_4703_1_14 p r) (ec41470_4703_1_112 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec41470_4703_1_759 p r) (ec41470_4703_1_112 p) h

private theorem ec41470_4703_1_764 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), Not (ec41470_4703_1_13 (ec41470_4703_1_14 p r) (ec41470_4703_1_112 p)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (h : Not (ec41470_4703_1_13 (ec41470_4703_1_14 p r) (ec41470_4703_1_112 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 8921468) ec41470_4703_1_135 (ec41470_4703_1_447 p r) (Nat.add ec41470_4703_1_467 ec41470_4703_1_474) (ec41470_4703_1_740 p r (ec41470_4703_1_708 p r (ec41470_4703_1_657 p r (ec41470_4703_1_453 p r ec41470_4703_1_338 ec41470_4703_1_333 Bool.false Bool.true (ec41470_4703_1_761 p r ec41470_4703_1_334 Bool.false (nat_lit 3199) (ec41470_4703_1_455 p r (ec41470_4703_1_760 p r) (ec41470_4703_1_234 p) ec41470_4703_1_226 ec41470_4703_1_231 (ec41470_4703_1_757 p r ec41470_4703_1_108 (ec41470_4703_1_760 p r) (ec41470_4703_1_419 p) (ec41470_4703_1_758 p r)) (ec41470_4703_1_762 p r ec41470_4703_1_115 (ec41470_4703_1_234 p) (ec41470_4703_1_427 p r) (ec41470_4703_1_451 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec41470_4703_1_759 p r) (ec41470_4703_1_229 p) (ec41470_4703_1_24 p r).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_4703_1_112 p) (ec41470_4703_1_759 p r) (ec41470_4703_1_48 p ec41470_4703_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 110))).1 (ec41470_4703_1_763 p r h))))) (ec41470_4703_1_761 p r ec41470_4703_1_330 Bool.true (nat_lit 3199) (ec41470_4703_1_459 p r (ec41470_4703_1_130 p) (ec41470_4703_1_760 p r) ec41470_4703_1_219 ec41470_4703_1_227 (ec41470_4703_1_757 p r ec41470_4703_1_95 (ec41470_4703_1_130 p) (ec41470_4703_1_408 p) (ec41470_4703_1_504 p r)) (ec41470_4703_1_762 p r ec41470_4703_1_108 (ec41470_4703_1_760 p r) (ec41470_4703_1_419 p) (ec41470_4703_1_758 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec41470_4703_1_112 p) (ec41470_4703_1_759 p r) (ec41470_4703_1_763 p r h) ((ec41470_4703_1_88 p).1 (ec41470_4703_1_502 p))))))))) ((by decide +kernel))

private theorem ec41470_4703_1_765 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), ec41470_4703_1_13 (ec41470_4703_1_14 p r) (ec41470_4703_1_112 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @Classical.byContradiction (ec41470_4703_1_13 (ec41470_4703_1_14 p r) (ec41470_4703_1_112 p)) (ec41470_4703_1_764 p r)

private theorem ec41470_4703_1_766 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), ec41470_4703_1_13 (ec41470_4703_1_10 p r) (ec41470_4703_1_101 p) → And (ec41470_4703_1_13 (ec41470_4703_1_14 p r) (ec41470_4703_1_112 p)) (ec41470_4703_1_13 (ec41470_4703_1_10 p r) (ec41470_4703_1_101 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @And.intro (ec41470_4703_1_13 (ec41470_4703_1_14 p r) (ec41470_4703_1_112 p)) (ec41470_4703_1_13 (ec41470_4703_1_10 p r) (ec41470_4703_1_101 p)) (ec41470_4703_1_765 p r)

private theorem ec41470_4703_1_767 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_422 ec41470_4703_1_444) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_735 p r (ec41470_4703_1_755 p r)

private theorem ec41470_4703_1_768 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) ec41470_4703_1_478 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_472 ec41470_4703_1_478) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_489 p r ec41470_4703_1_472 ec41470_4703_1_478 Bool.true Bool.false (ec41470_4703_1_767 p r)

private theorem ec41470_4703_1_769 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_417 ec41470_4703_1_465) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_742 p r (ec41470_4703_1_753 p r)

private theorem ec41470_4703_1_770 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) ec41470_4703_1_495 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_476 ec41470_4703_1_495) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_489 p r ec41470_4703_1_476 ec41470_4703_1_495 Bool.false Bool.true (ec41470_4703_1_769 p r)

private theorem ec41470_4703_1_771 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_472 ec41470_4703_1_478) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_768 p r (ec41470_4703_1_756 p r)

private theorem ec41470_4703_1_772 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) ec41470_4703_1_500 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.add ec41470_4703_1_497 ec41470_4703_1_500) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_489 p r ec41470_4703_1_497 ec41470_4703_1_500 Bool.true Bool.true (ec41470_4703_1_771 p r)

private theorem ec41470_4703_1_775 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_4703_1_481 p r) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_491 p r

private theorem ec41470_4703_1_776 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), Not (ec41470_4703_1_13 (ec41470_4703_1_10 p r) (ec41470_4703_1_101 p)) → @LT.lt Real Real.instLT (ec41470_4703_1_101 p) (ec41470_4703_1_773 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (h : Not (ec41470_4703_1_13 (ec41470_4703_1_10 p r) (ec41470_4703_1_101 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec41470_4703_1_773 p r) (ec41470_4703_1_101 p) h

private theorem ec41470_4703_1_777 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), Not (ec41470_4703_1_13 (ec41470_4703_1_10 p r) (ec41470_4703_1_101 p)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (h : Not (ec41470_4703_1_13 (ec41470_4703_1_10 p r) (ec41470_4703_1_101 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 371626099369597994080924) ec41470_4703_1_195 (ec41470_4703_1_479 p r) (Nat.add ec41470_4703_1_497 ec41470_4703_1_500) (ec41470_4703_1_772 p r (ec41470_4703_1_770 p r (ec41470_4703_1_754 p r (ec41470_4703_1_724 p r (ec41470_4703_1_489 p r ec41470_4703_1_389 ec41470_4703_1_378 Bool.false Bool.true (ec41470_4703_1_775 p r ec41470_4703_1_387 Bool.false (nat_lit 99) (ec41470_4703_1_487 p r (ec41470_4703_1_774 p r) (ec41470_4703_1_224 p) ec41470_4703_1_308 ec41470_4703_1_316 (ec41470_4703_1_484 p r ec41470_4703_1_182 (ec41470_4703_1_774 p r) (ec41470_4703_1_475 p) (ec41470_4703_1_506 p r)) (ec41470_4703_1_483 p r ec41470_4703_1_191 (ec41470_4703_1_224 p) (ec41470_4703_1_477 p r) (ec41470_4703_1_482 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec41470_4703_1_773 p r) (ec41470_4703_1_220 p) (ec41470_4703_1_24 p r).2.2.2.2 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_4703_1_101 p) (ec41470_4703_1_773 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_4703_1_29 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 500))).1 (ec41470_4703_1_776 p r h))))) (ec41470_4703_1_775 p r ec41470_4703_1_376 Bool.true (nat_lit 99) (ec41470_4703_1_615 p r (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec41470_4703_1_101 p) (ec41470_4703_1_773 p r) (ec41470_4703_1_776 p r h) ((ec41470_4703_1_78 p).1 (ec41470_4703_1_243 p)))))))))) ((by decide +kernel))

private theorem ec41470_4703_1_778 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), ec41470_4703_1_13 (ec41470_4703_1_10 p r) (ec41470_4703_1_101 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @Classical.byContradiction (ec41470_4703_1_13 (ec41470_4703_1_10 p r) (ec41470_4703_1_101 p)) (ec41470_4703_1_777 p r)

private theorem ec41470_4703_1_779 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (ec41470_4703_1_13 (ec41470_4703_1_14 p r) (ec41470_4703_1_112 p)) (ec41470_4703_1_13 (ec41470_4703_1_10 p r) (ec41470_4703_1_101 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_4703_1_766 p r (ec41470_4703_1_778 p r)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private theorem paths_q842_oai (expand : CanExpand p b.routing) :
    ∃ d : ℕ, log d ≤ p.X ^ 1200 ∧
      r.Path b r.start r.hub d ∧ r.Path b r.hub r.far d ∧ r.Path b r.hub r.pad d := by
  have grow {A B : ℝ} (grid : ∃ j, B = Expansion.level p.s A j)
      (bound : (p.s : ℝ) ^ 56 ≤ A ∧ A ≤ (p.s : ℝ) ^ 220 ∧ B ≤ p.X ^ 1000) :
      ∃ d : ℕ, log d ≤ p.X ^ 1100 ∧ r.Path b A B d := by
    obtain ⟨j, hj⟩ := grid
    exact expand _ _ _ bound.1 bound.2.1 hj bound.2.2
  obtain ⟨d₁, k₁, p₁⟩ := grow r.grid_hub (by 
                                               exact (ec41470_4531_1_852 p r (ec41470_4531_1_864 p r)))
  obtain ⟨d₂, k₂, p₂⟩ := grow r.grid_far (by 
                                               exact (ec41470_4617_1_751 p r (ec41470_4617_1_777_q842 p r)))
  obtain ⟨d₃, k₃, p₃⟩ := grow r.grid_pad (by 
                                               exact (ec41470_4703_1_751 p r (ec41470_4703_1_779 p r)))
  have hd := mul_pos (mul_pos p₁.pos p₂.pos) p₃.pos
  refine ⟨d₁ * d₂ * d₃, ?_,
    p₁.enlarge_q842 hd (dvd_mul_of_dvd_left (dvd_mul_right _ _) _),
    p₂.enlarge_q842 hd (dvd_mul_of_dvd_left (dvd_mul_left _ _) _),
    p₃.enlarge_q842 hd (dvd_mul_left _ _)⟩
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec41470_5001_1_303 d₁ d₂ d₃) (ec41470_5001_1_289 p)) (ec41470_5001_1_1145_q842 p r P b d₁ k₁ p₁ d₂ k₂ p₂ d₃ k₃ p₃))

end

end Plan
end OAI.NumberTheory.ABC.Effective.Fold
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Fold.Plan.paths_q842_oai := @OAI.NumberTheory.ABC.Effective.Fold.Plan.paths_q842_oai
