-- Prove2me | solution 1 for sudoku16_xor_panel_catalogue_masks_47104_49151
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:50:49.895188+00:00
-- url     : https://prove2.me/submissions/dff7f2df-c13d-4615-9584-23947122277e

import Definitions.hex_b4.hex_90.Def_sudoku16_xor_panel_catalogue_scan
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

private theorem verified0 : sudoku16_xor_panel_catalogue_scan 6 47104=true := by decide +kernel
private theorem verified1 : sudoku16_xor_panel_catalogue_scan 6 47168=true := by decide +kernel
private theorem verified2 : sudoku16_xor_panel_catalogue_scan 6 47232=true := by decide +kernel
private theorem verified3 : sudoku16_xor_panel_catalogue_scan 6 47296=true := by decide +kernel
private theorem verified4 : sudoku16_xor_panel_catalogue_scan 6 47360=true := by decide +kernel
private theorem verified5 : sudoku16_xor_panel_catalogue_scan 6 47424=true := by decide +kernel
private theorem verified6 : sudoku16_xor_panel_catalogue_scan 6 47488=true := by decide +kernel
private theorem verified7 : sudoku16_xor_panel_catalogue_scan 6 47552=true := by decide +kernel
private theorem verified8 : sudoku16_xor_panel_catalogue_scan 6 47616=true := by decide +kernel
private theorem verified9 : sudoku16_xor_panel_catalogue_scan 6 47680=true := by decide +kernel
private theorem verified10 : sudoku16_xor_panel_catalogue_scan 6 47744=true := by decide +kernel
private theorem verified11 : sudoku16_xor_panel_catalogue_scan 6 47808=true := by decide +kernel
private theorem verified12 : sudoku16_xor_panel_catalogue_scan 6 47872=true := by decide +kernel
private theorem verified13 : sudoku16_xor_panel_catalogue_scan 6 47936=true := by decide +kernel
private theorem verified14 : sudoku16_xor_panel_catalogue_scan 6 48000=true := by decide +kernel
private theorem verified15 : sudoku16_xor_panel_catalogue_scan 6 48064=true := by decide +kernel
private theorem verified16 : sudoku16_xor_panel_catalogue_scan 6 48128=true := by decide +kernel
private theorem verified17 : sudoku16_xor_panel_catalogue_scan 6 48192=true := by decide +kernel
private theorem verified18 : sudoku16_xor_panel_catalogue_scan 6 48256=true := by decide +kernel
private theorem verified19 : sudoku16_xor_panel_catalogue_scan 6 48320=true := by decide +kernel
private theorem verified20 : sudoku16_xor_panel_catalogue_scan 6 48384=true := by decide +kernel
private theorem verified21 : sudoku16_xor_panel_catalogue_scan 6 48448=true := by decide +kernel
private theorem verified22 : sudoku16_xor_panel_catalogue_scan 6 48512=true := by decide +kernel
private theorem verified23 : sudoku16_xor_panel_catalogue_scan 6 48576=true := by decide +kernel
private theorem verified24 : sudoku16_xor_panel_catalogue_scan 6 48640=true := by decide +kernel
private theorem verified25 : sudoku16_xor_panel_catalogue_scan 6 48704=true := by decide +kernel
private theorem verified26 : sudoku16_xor_panel_catalogue_scan 6 48768=true := by decide +kernel
private theorem verified27 : sudoku16_xor_panel_catalogue_scan 6 48832=true := by decide +kernel
private theorem verified28 : sudoku16_xor_panel_catalogue_scan 6 48896=true := by decide +kernel
private theorem verified29 : sudoku16_xor_panel_catalogue_scan 6 48960=true := by decide +kernel
private theorem verified30 : sudoku16_xor_panel_catalogue_scan 6 49024=true := by decide +kernel
private theorem verified31 : sudoku16_xor_panel_catalogue_scan 6 49088=true := by decide +kernel
theorem solution : sudoku16_xor_panel_catalogue_scan 11 47104=true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified0,verified1⟩),(Bool.and_eq_true_iff.mpr ⟨verified2,verified3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified4,verified5⟩),(Bool.and_eq_true_iff.mpr ⟨verified6,verified7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified8,verified9⟩),(Bool.and_eq_true_iff.mpr ⟨verified10,verified11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified12,verified13⟩),(Bool.and_eq_true_iff.mpr ⟨verified14,verified15⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified16,verified17⟩),(Bool.and_eq_true_iff.mpr ⟨verified18,verified19⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified20,verified21⟩),(Bool.and_eq_true_iff.mpr ⟨verified22,verified23⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified24,verified25⟩),(Bool.and_eq_true_iff.mpr ⟨verified26,verified27⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified28,verified29⟩),(Bool.and_eq_true_iff.mpr ⟨verified30,verified31⟩)⟩)⟩)⟩)⟩)
#print axioms solution
