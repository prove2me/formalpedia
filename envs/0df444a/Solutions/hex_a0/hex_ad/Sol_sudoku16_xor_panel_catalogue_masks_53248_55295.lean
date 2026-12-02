-- Prove2me | solution 1 for sudoku16_xor_panel_catalogue_masks_53248_55295
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T15:01:30.860163+00:00
-- url     : https://prove2.me/submissions/8d3022d1-33b6-4190-adcc-085ea71f60e2

import Definitions.hex_b4.hex_90.Def_sudoku16_xor_panel_catalogue_scan
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

private theorem verified0 : sudoku16_xor_panel_catalogue_scan 6 53248=true := by decide +kernel
private theorem verified1 : sudoku16_xor_panel_catalogue_scan 6 53312=true := by decide +kernel
private theorem verified2 : sudoku16_xor_panel_catalogue_scan 6 53376=true := by decide +kernel
private theorem verified3 : sudoku16_xor_panel_catalogue_scan 6 53440=true := by decide +kernel
private theorem verified4 : sudoku16_xor_panel_catalogue_scan 6 53504=true := by decide +kernel
private theorem verified5 : sudoku16_xor_panel_catalogue_scan 6 53568=true := by decide +kernel
private theorem verified6 : sudoku16_xor_panel_catalogue_scan 6 53632=true := by decide +kernel
private theorem verified7 : sudoku16_xor_panel_catalogue_scan 6 53696=true := by decide +kernel
private theorem verified8 : sudoku16_xor_panel_catalogue_scan 6 53760=true := by decide +kernel
private theorem verified9 : sudoku16_xor_panel_catalogue_scan 6 53824=true := by decide +kernel
private theorem verified10 : sudoku16_xor_panel_catalogue_scan 6 53888=true := by decide +kernel
private theorem verified11 : sudoku16_xor_panel_catalogue_scan 6 53952=true := by decide +kernel
private theorem verified12 : sudoku16_xor_panel_catalogue_scan 6 54016=true := by decide +kernel
private theorem verified13 : sudoku16_xor_panel_catalogue_scan 6 54080=true := by decide +kernel
private theorem verified14 : sudoku16_xor_panel_catalogue_scan 6 54144=true := by decide +kernel
private theorem verified15 : sudoku16_xor_panel_catalogue_scan 6 54208=true := by decide +kernel
private theorem verified16 : sudoku16_xor_panel_catalogue_scan 6 54272=true := by decide +kernel
private theorem verified17 : sudoku16_xor_panel_catalogue_scan 6 54336=true := by decide +kernel
private theorem verified18 : sudoku16_xor_panel_catalogue_scan 6 54400=true := by decide +kernel
private theorem verified19 : sudoku16_xor_panel_catalogue_scan 6 54464=true := by decide +kernel
private theorem verified20 : sudoku16_xor_panel_catalogue_scan 6 54528=true := by decide +kernel
private theorem verified21 : sudoku16_xor_panel_catalogue_scan 6 54592=true := by decide +kernel
private theorem verified22 : sudoku16_xor_panel_catalogue_scan 6 54656=true := by decide +kernel
private theorem verified23 : sudoku16_xor_panel_catalogue_scan 6 54720=true := by decide +kernel
private theorem verified24 : sudoku16_xor_panel_catalogue_scan 6 54784=true := by decide +kernel
private theorem verified25 : sudoku16_xor_panel_catalogue_scan 6 54848=true := by decide +kernel
private theorem verified26 : sudoku16_xor_panel_catalogue_scan 6 54912=true := by decide +kernel
private theorem verified27 : sudoku16_xor_panel_catalogue_scan 6 54976=true := by decide +kernel
private theorem verified28 : sudoku16_xor_panel_catalogue_scan 6 55040=true := by decide +kernel
private theorem verified29 : sudoku16_xor_panel_catalogue_scan 6 55104=true := by decide +kernel
private theorem verified30 : sudoku16_xor_panel_catalogue_scan 6 55168=true := by decide +kernel
private theorem verified31 : sudoku16_xor_panel_catalogue_scan 6 55232=true := by decide +kernel
theorem solution : sudoku16_xor_panel_catalogue_scan 11 53248=true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified0,verified1⟩),(Bool.and_eq_true_iff.mpr ⟨verified2,verified3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified4,verified5⟩),(Bool.and_eq_true_iff.mpr ⟨verified6,verified7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified8,verified9⟩),(Bool.and_eq_true_iff.mpr ⟨verified10,verified11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified12,verified13⟩),(Bool.and_eq_true_iff.mpr ⟨verified14,verified15⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified16,verified17⟩),(Bool.and_eq_true_iff.mpr ⟨verified18,verified19⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified20,verified21⟩),(Bool.and_eq_true_iff.mpr ⟨verified22,verified23⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified24,verified25⟩),(Bool.and_eq_true_iff.mpr ⟨verified26,verified27⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified28,verified29⟩),(Bool.and_eq_true_iff.mpr ⟨verified30,verified31⟩)⟩)⟩)⟩)⟩)
#print axioms solution
