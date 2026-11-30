-- Prove2me | solution 1 for Komlos.discrepancy_le_of_forall_norm_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:58:28.333789+00:00
-- url     : https://prove2.me/submissions/e0052d74-a70f-41e3-8245-4d32419ef5bb

module
public import Definitions.hex_a4.hex_4c.Def_Komlos_Approximation
public import Definitions.hex_b2.hex_d3.Def_Komlos_GridCase
public import Definitions.hex_2d.hex_81.Def_Komlos_Main
public import Theorems.hex_3f.hex_4a.Thm_Komlos_discrepancy_le_of_forall_sum_sq_le_one
public import Theorems.hex_66.hex_62.Thm_Komlos_cubeP_apply
public import Theorems.hex_ab.hex_5f.Thm_Komlos_cubeP_neg
public import Theorems.hex_57.hex_b0.Thm_Komlos_gridEmb_apply
public import Theorems.hex_fd.hex_9c.Thm_Komlos_gridF_neg
public import Theorems.hex_e5.hex_17.Thm_Komlos_push_apply
public import Theorems.hex_86.hex_12.Thm_Komlos_tent_neg
public import Theorems.hex_20.hex_e1.Thm_Komlos_tent_zero
public import Theorems.hex_fb.hex_a0.Thm_Komlos_tr_zero
attribute [local simp] Komlos.cubeP_apply
attribute [local simp] Komlos.cubeP_neg
attribute [local simp] Komlos.gridEmb_apply
attribute [local simp] Komlos.gridF_neg
attribute [local simp] Komlos.push_apply
attribute [local simp] Komlos.tent_neg
attribute [local simp] Komlos.tent_zero
attribute [local simp] Komlos.tr_zero



set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset Matrix
namespace Komlos
theorem _root_.solution {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → EuclideanSpace ℝ κ) (hv : ∀ i, ‖v i‖ ≤ 1) :
    discrepancy (Matrix.of fun k i ↦ v i k) ≤ 36 := by
  apply discrepancy_le_of_forall_sum_sq_le_one
  intro i
  simpa [EuclideanSpace.norm_sq_eq] using pow_le_one₀ (n := 2) (norm_nonneg _) (hv i)
end Komlos
