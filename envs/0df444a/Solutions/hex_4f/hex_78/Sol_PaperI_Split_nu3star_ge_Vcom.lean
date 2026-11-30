-- Prove2me | solution 1 for PaperI.Split.nu3star_ge_Vcom
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:00:44.584114+00:00
-- url     : https://prove2.me/submissions/945d9b1e-eaa9-4bac-ace6-1ccd3fbb0dd2

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
public import Theorems.hex_d5.hex_db.Thm_PaperI_Split_nu3star_ge_of_feasible
public import Theorems.hex_17.hex_77.Thm_PaperI_Split_w1_value
public import Theorems.hex_1b.hex_d5.Thm_PaperI_Split_deficit_algebra
public import Theorems.hex_31.hex_20.Thm_PaperI_Split_residual_duality
public import Theorems.hex_3d.hex_bb.Thm_PaperI_Split_wcom_feasible
public import Theorems.hex_24.hex_c4.Thm_PaperI_Split_wcom_sum_split

set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
attribute [instance] Split.fι
open PaperI.Split
variable (G : Split)
namespace PaperI.Split
theorem _root_.solution :
    (G.bge2 : ℝ) / 2 + G.Mcov ≤ G.nu3star := by
  obtain ⟨w2, hw2, hw2val⟩ := residual_duality G
  have hval : (∑ T, wcom G w2 T) = (G.bge2 : ℝ) / 2 + G.Mcov := by
    rw [wcom_sum_split G w2, hw2val, w1_value]
    linarith [deficit_algebra G]
  calc (G.bge2 : ℝ) / 2 + G.Mcov = ∑ T, wcom G w2 T := hval.symm
    _ ≤ G.nu3star := nu3star_ge_of_feasible G (wcom_feasible G w2 hw2)
end PaperI.Split
