-- Prove2me | solution 1 for sudoku16_xor_panel_catalogue_masks_12288_14335
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:08:08.383989+00:00
-- url     : https://prove2.me/submissions/fd9691cc-31bd-480e-a142-9c759c060142

import Definitions.hex_b4.hex_90.Def_sudoku16_xor_panel_catalogue_scan
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

private theorem verified0 : sudoku16_xor_panel_catalogue_scan 6 12288=true := by decide +kernel
private theorem verified1 : sudoku16_xor_panel_catalogue_scan 6 12352=true := by decide +kernel
private theorem verified2 : sudoku16_xor_panel_catalogue_scan 6 12416=true := by decide +kernel
private theorem verified3 : sudoku16_xor_panel_catalogue_scan 6 12480=true := by decide +kernel
private theorem verified4 : sudoku16_xor_panel_catalogue_scan 6 12544=true := by decide +kernel
private theorem verified5 : sudoku16_xor_panel_catalogue_scan 6 12608=true := by decide +kernel
private theorem verified6 : sudoku16_xor_panel_catalogue_scan 6 12672=true := by decide +kernel
private theorem verified7 : sudoku16_xor_panel_catalogue_scan 6 12736=true := by decide +kernel
private theorem verified8 : sudoku16_xor_panel_catalogue_scan 6 12800=true := by decide +kernel
private theorem verified9 : sudoku16_xor_panel_catalogue_scan 6 12864=true := by decide +kernel
private theorem verified10 : sudoku16_xor_panel_catalogue_scan 6 12928=true := by decide +kernel
private theorem verified11 : sudoku16_xor_panel_catalogue_scan 6 12992=true := by decide +kernel
private theorem verified12 : sudoku16_xor_panel_catalogue_scan 6 13056=true := by decide +kernel
private theorem verified13 : sudoku16_xor_panel_catalogue_scan 6 13120=true := by decide +kernel
private theorem verified14 : sudoku16_xor_panel_catalogue_scan 6 13184=true := by decide +kernel
private theorem verified15 : sudoku16_xor_panel_catalogue_scan 6 13248=true := by decide +kernel
private theorem verified16 : sudoku16_xor_panel_catalogue_scan 6 13312=true := by decide +kernel
private theorem verified17 : sudoku16_xor_panel_catalogue_scan 6 13376=true := by decide +kernel
private theorem verified18 : sudoku16_xor_panel_catalogue_scan 6 13440=true := by decide +kernel
private theorem verified19 : sudoku16_xor_panel_catalogue_scan 6 13504=true := by decide +kernel
private theorem verified20 : sudoku16_xor_panel_catalogue_scan 6 13568=true := by decide +kernel
private theorem verified21 : sudoku16_xor_panel_catalogue_scan 6 13632=true := by decide +kernel
private theorem verified22 : sudoku16_xor_panel_catalogue_scan 6 13696=true := by decide +kernel
private theorem verified23 : sudoku16_xor_panel_catalogue_scan 6 13760=true := by decide +kernel
private theorem verified24 : sudoku16_xor_panel_catalogue_scan 6 13824=true := by decide +kernel
private theorem verified25 : sudoku16_xor_panel_catalogue_scan 6 13888=true := by decide +kernel
private theorem verified26 : sudoku16_xor_panel_catalogue_scan 6 13952=true := by decide +kernel
private theorem verified27 : sudoku16_xor_panel_catalogue_scan 6 14016=true := by decide +kernel
private theorem verified28 : sudoku16_xor_panel_catalogue_scan 6 14080=true := by decide +kernel
private theorem verified29 : sudoku16_xor_panel_catalogue_scan 6 14144=true := by decide +kernel
private theorem verified30 : sudoku16_xor_panel_catalogue_scan 6 14208=true := by decide +kernel
private theorem verified31 : sudoku16_xor_panel_catalogue_scan 6 14272=true := by decide +kernel
theorem solution : sudoku16_xor_panel_catalogue_scan 11 12288=true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified0,verified1⟩),(Bool.and_eq_true_iff.mpr ⟨verified2,verified3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified4,verified5⟩),(Bool.and_eq_true_iff.mpr ⟨verified6,verified7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified8,verified9⟩),(Bool.and_eq_true_iff.mpr ⟨verified10,verified11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified12,verified13⟩),(Bool.and_eq_true_iff.mpr ⟨verified14,verified15⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified16,verified17⟩),(Bool.and_eq_true_iff.mpr ⟨verified18,verified19⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified20,verified21⟩),(Bool.and_eq_true_iff.mpr ⟨verified22,verified23⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified24,verified25⟩),(Bool.and_eq_true_iff.mpr ⟨verified26,verified27⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified28,verified29⟩),(Bool.and_eq_true_iff.mpr ⟨verified30,verified31⟩)⟩)⟩)⟩)⟩)
#print axioms solution
