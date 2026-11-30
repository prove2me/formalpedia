-- Prove2me | solution 1 for FeinbergLiang.ACOE.inventory_discounted_structure
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:25:16.655583+00:00
-- url     : https://prove2.me/submissions/1d0d4f44-71fe-4256-9e54-c2f8cf40c71b

import Mathlib
import Definitions.hex_19.hex_c7.Def_FeinbergLiang_ACOE_MDP
import Definitions.hex_4c.hex_59.Def_FeinbergLiang_ACOE_Inventory
import Theorems.hex_9b.hex_34.Thm_FeinbergLiang_ACOE_inventory_valueIter_fixedPoint
import Theorems.hex_e3.hex_13.Thm_FeinbergLiang_ACOE_inventory_fixedPoint_structure
import Theorems.hex_4c.hex_e7.Thm_FeinbergLiang_ACOE_valueIter_le_vDisc
import Theorems.hex_ce.hex_89.Thm_FeinbergLiang_ACOE_vDisc_stationary_le_of_super
import Theorems.hex_d1.hex_20.Thm_FeinbergLiang_ACOE_inventory_basic
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal
open FeinbergLiang.ACOE

theorem solution (D : InventoryData) (β : ℝ) (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (hβs : alphaStar D < (β : EReal)) :
    (∀ x, vOpt (inventoryMDP D) β x ≠ ⊤) ∧
    Continuous (fun x => (vOpt (inventoryMDP D) β x).toReal) ∧
    KConvex D.K (fun x => (vOpt (inventoryMDP D) β x).toReal) ∧
    (∀ x (a : ℝ≥0), vOpt (inventoryMDP D) β x ≤ (inventoryMDP D).cost x a +
        ENNReal.ofReal β * ∫⁻ y, vOpt (inventoryMDP D) β y ∂((inventoryMDP D).q (x, a))) ∧
    ∃ s S : ℝ, s ≤ S ∧
      IsDiscOptimal (inventoryMDP D)
        (Policy.ofStationary (sSPolicy s S) (measurable_sSPolicy s S)) β := by
  obtain ⟨W, V, hWm, hW0, hW, hVW, hVm, hVl, hVf, hVK, hle, heq⟩ :=
    inventory_valueIter_fixedPoint D β hβ
  have hc := (inventory_basic D).1
  obtain ⟨hcont, s, S, hsS, hpol⟩ :=
    inventory_fixedPoint_structure D β hβ hβs V hVm hVl hVf hVK hle heq
  have hVle : ∀ x, V x ≤ vOpt (inventoryMDP D) β x := fun x =>
    le_iInf fun π => (hVW x).trans (iSup_le fun N =>
      (valueIter_le_vDisc (inventoryMDP D) hc β hβ.1 W hWm hW0 hW π N x).2)
  have hφ : ∀ x, vDisc (inventoryMDP D)
      (Policy.ofStationary (sSPolicy s S) (measurable_sSPolicy s S)) β x ≤ V x := fun x =>
    vDisc_stationary_le_of_super (inventoryMDP D) hc (sSPolicy s S) (measurable_sSPolicy s S) β hβ.1
      V hVm (fun x => (hpol x).ge) x
  have hopt : ∀ x, vOpt (inventoryMDP D) β x ≤ vDisc (inventoryMDP D)
      (Policy.ofStationary (sSPolicy s S) (measurable_sSPolicy s S)) β x := fun x => iInf_le _ _
  have hEq : vOpt (inventoryMDP D) β = V := funext fun x =>
    le_antisymm ((hopt x).trans (hφ x)) (hVle x)
  refine ⟨?_, ?_, ?_, ?_, s, S, hsS, ?_⟩
  · rw [hEq]; exact hVf
  · rw [hEq]; exact hcont
  · rw [hEq]; exact hVK
  · rw [hEq]; exact hle
  · intro x
    refine le_antisymm ?_ (hopt x)
    rw [hEq]; exact hφ x
