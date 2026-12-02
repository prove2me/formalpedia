-- Prove2me | solution 1 for sudoku16_xor_panel_catalogue_masks_22528_24575
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:20:48.67415+00:00
-- url     : https://prove2.me/submissions/5a675c05-ff32-4dd7-bd72-1de6b49c2de4

import Definitions.hex_b4.hex_90.Def_sudoku16_xor_panel_catalogue_scan
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

private theorem verified0 : sudoku16_xor_panel_catalogue_scan 6 22528=true := by decide +kernel
private theorem verified1 : sudoku16_xor_panel_catalogue_scan 6 22592=true := by decide +kernel
private theorem verified2 : sudoku16_xor_panel_catalogue_scan 6 22656=true := by decide +kernel
private theorem verified3 : sudoku16_xor_panel_catalogue_scan 6 22720=true := by decide +kernel
private theorem verified4 : sudoku16_xor_panel_catalogue_scan 6 22784=true := by decide +kernel
private theorem verified5 : sudoku16_xor_panel_catalogue_scan 6 22848=true := by decide +kernel
private theorem verified6 : sudoku16_xor_panel_catalogue_scan 6 22912=true := by decide +kernel
private theorem verified7 : sudoku16_xor_panel_catalogue_scan 6 22976=true := by decide +kernel
private theorem verified8 : sudoku16_xor_panel_catalogue_scan 6 23040=true := by decide +kernel
private theorem verified9 : sudoku16_xor_panel_catalogue_scan 6 23104=true := by decide +kernel
private theorem verified10 : sudoku16_xor_panel_catalogue_scan 6 23168=true := by decide +kernel
private theorem verified11 : sudoku16_xor_panel_catalogue_scan 6 23232=true := by decide +kernel
private theorem verified12 : sudoku16_xor_panel_catalogue_scan 6 23296=true := by decide +kernel
private theorem verified13 : sudoku16_xor_panel_catalogue_scan 6 23360=true := by decide +kernel
private theorem verified14 : sudoku16_xor_panel_catalogue_scan 6 23424=true := by decide +kernel
private theorem verified15 : sudoku16_xor_panel_catalogue_scan 6 23488=true := by decide +kernel
private theorem verified16 : sudoku16_xor_panel_catalogue_scan 6 23552=true := by decide +kernel
private theorem verified17 : sudoku16_xor_panel_catalogue_scan 6 23616=true := by decide +kernel
private theorem verified18 : sudoku16_xor_panel_catalogue_scan 6 23680=true := by decide +kernel
private theorem verified19 : sudoku16_xor_panel_catalogue_scan 6 23744=true := by decide +kernel
private theorem verified20 : sudoku16_xor_panel_catalogue_scan 6 23808=true := by decide +kernel
private theorem verified21 : sudoku16_xor_panel_catalogue_scan 6 23872=true := by decide +kernel
private theorem verified22 : sudoku16_xor_panel_catalogue_scan 6 23936=true := by decide +kernel
private theorem verified23 : sudoku16_xor_panel_catalogue_scan 6 24000=true := by decide +kernel
private theorem verified24 : sudoku16_xor_panel_catalogue_scan 6 24064=true := by decide +kernel
private theorem verified25 : sudoku16_xor_panel_catalogue_scan 6 24128=true := by decide +kernel
private theorem verified26 : sudoku16_xor_panel_catalogue_scan 6 24192=true := by decide +kernel
private theorem verified27 : sudoku16_xor_panel_catalogue_scan 6 24256=true := by decide +kernel
private theorem verified28 : sudoku16_xor_panel_catalogue_scan 6 24320=true := by decide +kernel
private theorem verified29 : sudoku16_xor_panel_catalogue_scan 6 24384=true := by decide +kernel
private theorem verified30 : sudoku16_xor_panel_catalogue_scan 6 24448=true := by decide +kernel
private theorem verified31 : sudoku16_xor_panel_catalogue_scan 6 24512=true := by decide +kernel
theorem solution : sudoku16_xor_panel_catalogue_scan 11 22528=true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified0,verified1⟩),(Bool.and_eq_true_iff.mpr ⟨verified2,verified3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified4,verified5⟩),(Bool.and_eq_true_iff.mpr ⟨verified6,verified7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified8,verified9⟩),(Bool.and_eq_true_iff.mpr ⟨verified10,verified11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified12,verified13⟩),(Bool.and_eq_true_iff.mpr ⟨verified14,verified15⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified16,verified17⟩),(Bool.and_eq_true_iff.mpr ⟨verified18,verified19⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified20,verified21⟩),(Bool.and_eq_true_iff.mpr ⟨verified22,verified23⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified24,verified25⟩),(Bool.and_eq_true_iff.mpr ⟨verified26,verified27⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified28,verified29⟩),(Bool.and_eq_true_iff.mpr ⟨verified30,verified31⟩)⟩)⟩)⟩)⟩)
#print axioms solution
