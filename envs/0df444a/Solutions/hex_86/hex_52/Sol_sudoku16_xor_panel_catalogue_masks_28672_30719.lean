-- Prove2me | solution 1 for sudoku16_xor_panel_catalogue_masks_28672_30719
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:31:51.716983+00:00
-- url     : https://prove2.me/submissions/6be31a06-e00a-47b7-8ea3-cf9d0289d455

import Definitions.hex_b4.hex_90.Def_sudoku16_xor_panel_catalogue_scan
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

private theorem verified0 : sudoku16_xor_panel_catalogue_scan 6 28672=true := by decide +kernel
private theorem verified1 : sudoku16_xor_panel_catalogue_scan 6 28736=true := by decide +kernel
private theorem verified2 : sudoku16_xor_panel_catalogue_scan 6 28800=true := by decide +kernel
private theorem verified3 : sudoku16_xor_panel_catalogue_scan 6 28864=true := by decide +kernel
private theorem verified4 : sudoku16_xor_panel_catalogue_scan 6 28928=true := by decide +kernel
private theorem verified5 : sudoku16_xor_panel_catalogue_scan 6 28992=true := by decide +kernel
private theorem verified6 : sudoku16_xor_panel_catalogue_scan 6 29056=true := by decide +kernel
private theorem verified7 : sudoku16_xor_panel_catalogue_scan 6 29120=true := by decide +kernel
private theorem verified8 : sudoku16_xor_panel_catalogue_scan 6 29184=true := by decide +kernel
private theorem verified9 : sudoku16_xor_panel_catalogue_scan 6 29248=true := by decide +kernel
private theorem verified10 : sudoku16_xor_panel_catalogue_scan 6 29312=true := by decide +kernel
private theorem verified11 : sudoku16_xor_panel_catalogue_scan 6 29376=true := by decide +kernel
private theorem verified12 : sudoku16_xor_panel_catalogue_scan 6 29440=true := by decide +kernel
private theorem verified13 : sudoku16_xor_panel_catalogue_scan 6 29504=true := by decide +kernel
private theorem verified14 : sudoku16_xor_panel_catalogue_scan 6 29568=true := by decide +kernel
private theorem verified15 : sudoku16_xor_panel_catalogue_scan 6 29632=true := by decide +kernel
private theorem verified16 : sudoku16_xor_panel_catalogue_scan 6 29696=true := by decide +kernel
private theorem verified17 : sudoku16_xor_panel_catalogue_scan 6 29760=true := by decide +kernel
private theorem verified18 : sudoku16_xor_panel_catalogue_scan 6 29824=true := by decide +kernel
private theorem verified19 : sudoku16_xor_panel_catalogue_scan 6 29888=true := by decide +kernel
private theorem verified20 : sudoku16_xor_panel_catalogue_scan 6 29952=true := by decide +kernel
private theorem verified21 : sudoku16_xor_panel_catalogue_scan 6 30016=true := by decide +kernel
private theorem verified22 : sudoku16_xor_panel_catalogue_scan 6 30080=true := by decide +kernel
private theorem verified23 : sudoku16_xor_panel_catalogue_scan 6 30144=true := by decide +kernel
private theorem verified24 : sudoku16_xor_panel_catalogue_scan 6 30208=true := by decide +kernel
private theorem verified25 : sudoku16_xor_panel_catalogue_scan 6 30272=true := by decide +kernel
private theorem verified26 : sudoku16_xor_panel_catalogue_scan 6 30336=true := by decide +kernel
private theorem verified27 : sudoku16_xor_panel_catalogue_scan 6 30400=true := by decide +kernel
private theorem verified28 : sudoku16_xor_panel_catalogue_scan 6 30464=true := by decide +kernel
private theorem verified29 : sudoku16_xor_panel_catalogue_scan 6 30528=true := by decide +kernel
private theorem verified30 : sudoku16_xor_panel_catalogue_scan 6 30592=true := by decide +kernel
private theorem verified31 : sudoku16_xor_panel_catalogue_scan 6 30656=true := by decide +kernel
theorem solution : sudoku16_xor_panel_catalogue_scan 11 28672=true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified0,verified1⟩),(Bool.and_eq_true_iff.mpr ⟨verified2,verified3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified4,verified5⟩),(Bool.and_eq_true_iff.mpr ⟨verified6,verified7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified8,verified9⟩),(Bool.and_eq_true_iff.mpr ⟨verified10,verified11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified12,verified13⟩),(Bool.and_eq_true_iff.mpr ⟨verified14,verified15⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified16,verified17⟩),(Bool.and_eq_true_iff.mpr ⟨verified18,verified19⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified20,verified21⟩),(Bool.and_eq_true_iff.mpr ⟨verified22,verified23⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified24,verified25⟩),(Bool.and_eq_true_iff.mpr ⟨verified26,verified27⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified28,verified29⟩),(Bool.and_eq_true_iff.mpr ⟨verified30,verified31⟩)⟩)⟩)⟩)⟩)
#print axioms solution
