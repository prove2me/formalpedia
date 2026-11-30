-- Prove2me | solution 1 for HsVirial.norm_mayerKernel_real_le_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:39:01.318214+00:00
-- url     : https://prove2.me/submissions/1433902b-885d-47b8-a998-2db57e1a2b5b

import Definitions.hex_e8.hex_d4.Def_MayerNBC
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Definitions.hex_42.hex_d1.Def_HardSphereNBC
import Theorems.hex_7b.hex_ae.Thm_HsVirial_hardSpherePosition_zero
import Theorems.hex_a3.hex_dd.Thm_HsVirial_hardSpherePosition_free
import Theorems.hex_ea.hex_a0.Thm_HsVirial_hardSphereActiveExact_mk
import Theorems.hex_87.hex_ac.Thm_HsVirial_hardSphereEdgeDistance_mk
import Theorems.hex_50.hex_9d.Thm_HsVirial_norm_bond_le_one
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
import Theorems.hex_9f.hex_47.Thm_HsVirial_graphicMatroid_ground
import Theorems.hex_b9.hex_41.Thm_HsVirial_hardSphereActive_mk
import Theorems.hex_a1.hex_9c.Thm_HsVirial_mem_cycleEdgeFinset
import Theorems.hex_b0.hex_86.Thm_HsVirial_mem_graphEdgeFinset
attribute [local simp] HsVirial.coe_graphEdgeFinset
attribute [local simp] HsVirial.graphicMatroid_ground
attribute [local simp] HsVirial.hardSphereActive_mk
attribute [local simp] HsVirial.mem_cycleEdgeFinset
attribute [local simp] HsVirial.mem_graphEdgeFinset


attribute [local simp] HsVirial.hardSpherePosition_zero
attribute [local simp] HsVirial.hardSpherePosition_free
attribute [local simp] HsVirial.hardSphereActiveExact_mk
attribute [local simp] HsVirial.hardSphereEdgeDistance_mk

set_option autoImplicit true
open HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution {V : Type*} [Fintype V] [DecidableEq V]
    [LinearOrder (Sym2 V)] (x : Sym2 V → Bool) :
    ‖(mayerKernel x : ℝ)‖ ≤
      (completeConnectedEdgeSubsets (V := V)).card := by
  have hterm : ∀ A : Finset (Sym2 V),
      ‖(∏ e ∈ A, (bond x e : ℝ))‖ ≤ (1 : ℝ) := by
    intro A
    rw [norm_prod]
    calc
      ∏ e ∈ A, ‖(bond x e : ℝ)‖ ≤ ∏ _e ∈ A, (1 : ℝ) := by
        apply Finset.prod_le_prod
        · intro e he
          exact norm_nonneg _
        · intro e he
          exact norm_bond_le_one x e
      _ = 1 := by simp
  calc
    ‖(mayerKernel x : ℝ)‖ =
        ‖∑ A ∈ completeConnectedEdgeSubsets (V := V),
          (∏ e ∈ A, (bond x e : ℝ))‖ := by
      simp only [mayerKernel, Int.cast_sum, Int.cast_prod]
    _ ≤ ∑ A ∈ completeConnectedEdgeSubsets (V := V),
        ‖∏ e ∈ A, (bond x e : ℝ)‖ := by
      exact norm_sum_le _ _
    _ ≤ ∑ _A ∈ completeConnectedEdgeSubsets (V := V), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro A hA
      exact hterm A
    _ = (completeConnectedEdgeSubsets (V := V)).card := by simp
end HsVirial
