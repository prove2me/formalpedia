-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.MainFloorDomain.exists_original_hull
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T05:00:11.446217+00:00
-- url     : https://prove2.me/submissions/192d003d-6b17-4016-b130-de35e5e86888

import Definitions.hex_8f.hex_62.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFloorContract
import Definitions.hex_05.hex_90.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFloorPayloads
import Definitions.hex_ca.hex_4d.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainFloorActualDomain
import Definitions.hex_5e.hex_29.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainFloorBoxes
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Theorems.hex_f7.hex_a4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainFloorHulls_Cell000_hull
import Theorems.hex_71.hex_88.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainFloorHulls_Cell001_hull
import Theorems.hex_54.hex_01.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainFloorHulls_Cell002_hull
import Theorems.hex_9b.hex_e6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainFloorHulls_Cell003_hull
import Theorems.hex_7e.hex_69.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainFloorHulls_Cell004_hull
import Theorems.hex_d6.hex_f6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainFloorHulls_Cell005_hull
import Theorems.hex_7f.hex_e3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainFloorHulls_Cell006_hull
import Theorems.hex_d3.hex_11.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainFloorHulls_Cell007_hull
import Theorems.hex_14.hex_a1.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_MainFloorDomain_exists_original_box
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten.AboveExponent.Checks.MainFloor
theorem _root_.solution {n : Fin 3 → ℝ} (h : MainFloorDomain n) :
    ∃ (c : Fin 8) (w : Fin (floorCellPayloads c).vertexCount → ℝ),
      (∀ v,0 ≤ w v) ∧ (∑ v,w v)=1 ∧
      ∀ j,(∑ v,w v*(((floorCellPayloads c).parameters v).point j:ℝ))=n j := by
  obtain ⟨c,hc⟩ := h.exists_original_box
  have hpay (c : Fin 8) (hc : (mainFloorBoxes c).Contains (n 0) (n 1) (n 2)) :
      ∃ w : Fin (floorCellPayloads c).vertexCount → ℝ,(∀ v,0 ≤ w v) ∧ (∑ v,w v)=1 ∧
        ∀ j,(∑ v,w v*(((floorCellPayloads c).parameters v).point j:ℝ))=
          (![n 0,n 1,n 2]:Fin 3 → ℝ) j := by
    have ho1 := h.order01
    have ho2 := h.order12
    have hs := h.size
    have hshort := h.short12
    have hdrift := h.drift2
    fin_cases c
    · change ∃ w : Fin floorCellPayload000.vertexCount → ℝ,(∀ v,0 ≤ w v) ∧ (∑ v,w v)=1 ∧
        ∀ j,(∑ v,w v*((floorCellPayload000.parameters v).point j:ℝ))=
          (![n 0,n 1,n 2]:Fin 3 → ℝ) j
      norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mainFloorBoxes,MainFloorBox.Contains] at hc
      rcases hc with ⟨ha0,ha1,hb0,hb1,hm0,hm1⟩
      apply Checks.MainFloorHulls.Cell000.hull (n 0) (n 1) (n 2) <;>
        linarith only [ho1,ho2,hs,hshort,hdrift,ha0,ha1,hb0,hb1,hm0,hm1]
    · change ∃ w : Fin floorCellPayload001.vertexCount → ℝ,(∀ v,0 ≤ w v) ∧ (∑ v,w v)=1 ∧
        ∀ j,(∑ v,w v*((floorCellPayload001.parameters v).point j:ℝ))=
          (![n 0,n 1,n 2]:Fin 3 → ℝ) j
      norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mainFloorBoxes,MainFloorBox.Contains] at hc
      rcases hc with ⟨ha0,ha1,hb0,hb1,hm0,hm1⟩
      apply Checks.MainFloorHulls.Cell001.hull (n 0) (n 1) (n 2) <;>
        linarith only [ho1,ho2,hs,hshort,hdrift,ha0,ha1,hb0,hb1,hm0,hm1]
    · change ∃ w : Fin floorCellPayload002.vertexCount → ℝ,(∀ v,0 ≤ w v) ∧ (∑ v,w v)=1 ∧
        ∀ j,(∑ v,w v*((floorCellPayload002.parameters v).point j:ℝ))=
          (![n 0,n 1,n 2]:Fin 3 → ℝ) j
      norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mainFloorBoxes,MainFloorBox.Contains] at hc
      rcases hc with ⟨ha0,ha1,hb0,hb1,hm0,hm1⟩
      apply Checks.MainFloorHulls.Cell002.hull (n 0) (n 1) (n 2) <;>
        linarith only [ho1,ho2,hs,hshort,hdrift,ha0,ha1,hb0,hb1,hm0,hm1]
    · change ∃ w : Fin floorCellPayload003.vertexCount → ℝ,(∀ v,0 ≤ w v) ∧ (∑ v,w v)=1 ∧
        ∀ j,(∑ v,w v*((floorCellPayload003.parameters v).point j:ℝ))=
          (![n 0,n 1,n 2]:Fin 3 → ℝ) j
      norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mainFloorBoxes,MainFloorBox.Contains] at hc
      rcases hc with ⟨ha0,ha1,hb0,hb1,hm0,hm1⟩
      apply Checks.MainFloorHulls.Cell003.hull (n 0) (n 1) (n 2) <;>
        linarith only [ho1,ho2,hs,hshort,hdrift,ha0,ha1,hb0,hb1,hm0,hm1]
    · change ∃ w : Fin floorCellPayload004.vertexCount → ℝ,(∀ v,0 ≤ w v) ∧ (∑ v,w v)=1 ∧
        ∀ j,(∑ v,w v*((floorCellPayload004.parameters v).point j:ℝ))=
          (![n 0,n 1,n 2]:Fin 3 → ℝ) j
      norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mainFloorBoxes,MainFloorBox.Contains] at hc
      rcases hc with ⟨ha0,ha1,hb0,hb1,hm0,hm1⟩
      apply Checks.MainFloorHulls.Cell004.hull (n 0) (n 1) (n 2) <;>
        linarith only [ho1,ho2,hs,hshort,hdrift,ha0,ha1,hb0,hb1,hm0,hm1]
    · change ∃ w : Fin floorCellPayload005.vertexCount → ℝ,(∀ v,0 ≤ w v) ∧ (∑ v,w v)=1 ∧
        ∀ j,(∑ v,w v*((floorCellPayload005.parameters v).point j:ℝ))=
          (![n 0,n 1,n 2]:Fin 3 → ℝ) j
      norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mainFloorBoxes,MainFloorBox.Contains] at hc
      rcases hc with ⟨ha0,ha1,hb0,hb1,hm0,hm1⟩
      apply Checks.MainFloorHulls.Cell005.hull (n 0) (n 1) (n 2) <;>
        linarith only [ho1,ho2,hs,hshort,hdrift,ha0,ha1,hb0,hb1,hm0,hm1]
    · change ∃ w : Fin floorCellPayload006.vertexCount → ℝ,(∀ v,0 ≤ w v) ∧ (∑ v,w v)=1 ∧
        ∀ j,(∑ v,w v*((floorCellPayload006.parameters v).point j:ℝ))=
          (![n 0,n 1,n 2]:Fin 3 → ℝ) j
      norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mainFloorBoxes,MainFloorBox.Contains] at hc
      rcases hc with ⟨ha0,ha1,hb0,hb1,hm0,hm1⟩
      apply Checks.MainFloorHulls.Cell006.hull (n 0) (n 1) (n 2) <;>
        linarith only [ho1,ho2,hs,hshort,hdrift,ha0,ha1,hb0,hb1,hm0,hm1]
    · change ∃ w : Fin floorCellPayload007.vertexCount → ℝ,(∀ v,0 ≤ w v) ∧ (∑ v,w v)=1 ∧
        ∀ j,(∑ v,w v*((floorCellPayload007.parameters v).point j:ℝ))=
          (![n 0,n 1,n 2]:Fin 3 → ℝ) j
      norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mainFloorBoxes,MainFloorBox.Contains] at hc
      rcases hc with ⟨ha0,ha1,hb0,hb1,hm0,hm1⟩
      apply Checks.MainFloorHulls.Cell007.hull (n 0) (n 1) (n 2) <;>
        linarith only [ho1,ho2,hs,hshort,hdrift,ha0,ha1,hb0,hb1,hm0,hm1]
  obtain ⟨w,hw,hs,hn⟩ := hpay c hc
  refine ⟨c,w,hw,hs,?_⟩
  intro j
  have he : (![n 0,n 1,n 2]:Fin 3 → ℝ) j=n j := by fin_cases j <;> rfl
  exact (hn j).trans he
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
