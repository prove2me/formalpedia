-- Prove2me | solution 1 for sudoku16_xor_panel_catalogue_masks_57344_59391
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T15:06:53.327369+00:00
-- url     : https://prove2.me/submissions/db681137-571e-4e1f-b052-58513a62174d

import Definitions.hex_b4.hex_90.Def_sudoku16_xor_panel_catalogue_scan
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

private theorem verified0 : sudoku16_xor_panel_catalogue_scan 6 57344=true := by decide +kernel
private theorem verified1 : sudoku16_xor_panel_catalogue_scan 6 57408=true := by decide +kernel
private theorem verified2 : sudoku16_xor_panel_catalogue_scan 6 57472=true := by decide +kernel
private theorem verified3 : sudoku16_xor_panel_catalogue_scan 6 57536=true := by decide +kernel
private theorem verified4 : sudoku16_xor_panel_catalogue_scan 6 57600=true := by decide +kernel
private theorem verified5 : sudoku16_xor_panel_catalogue_scan 6 57664=true := by decide +kernel
private theorem verified6 : sudoku16_xor_panel_catalogue_scan 6 57728=true := by decide +kernel
private theorem verified7 : sudoku16_xor_panel_catalogue_scan 6 57792=true := by decide +kernel
private theorem verified8 : sudoku16_xor_panel_catalogue_scan 6 57856=true := by decide +kernel
private theorem verified9 : sudoku16_xor_panel_catalogue_scan 6 57920=true := by decide +kernel
private theorem verified10 : sudoku16_xor_panel_catalogue_scan 6 57984=true := by decide +kernel
private theorem verified11 : sudoku16_xor_panel_catalogue_scan 6 58048=true := by decide +kernel
private theorem verified12 : sudoku16_xor_panel_catalogue_scan 6 58112=true := by decide +kernel
private theorem verified13 : sudoku16_xor_panel_catalogue_scan 6 58176=true := by decide +kernel
private theorem verified14 : sudoku16_xor_panel_catalogue_scan 6 58240=true := by decide +kernel
private theorem verified15 : sudoku16_xor_panel_catalogue_scan 6 58304=true := by decide +kernel
private theorem verified16 : sudoku16_xor_panel_catalogue_scan 6 58368=true := by decide +kernel
private theorem verified17 : sudoku16_xor_panel_catalogue_scan 6 58432=true := by decide +kernel
private theorem verified18 : sudoku16_xor_panel_catalogue_scan 6 58496=true := by decide +kernel
private theorem verified19 : sudoku16_xor_panel_catalogue_scan 6 58560=true := by decide +kernel
private theorem verified20 : sudoku16_xor_panel_catalogue_scan 6 58624=true := by decide +kernel
private theorem verified21 : sudoku16_xor_panel_catalogue_scan 6 58688=true := by decide +kernel
private theorem verified22 : sudoku16_xor_panel_catalogue_scan 6 58752=true := by decide +kernel
private theorem verified23 : sudoku16_xor_panel_catalogue_scan 6 58816=true := by decide +kernel
private theorem verified24 : sudoku16_xor_panel_catalogue_scan 6 58880=true := by decide +kernel
private theorem verified25 : sudoku16_xor_panel_catalogue_scan 6 58944=true := by decide +kernel
private theorem verified26 : sudoku16_xor_panel_catalogue_scan 6 59008=true := by decide +kernel
private theorem verified27 : sudoku16_xor_panel_catalogue_scan 6 59072=true := by decide +kernel
private theorem verified28 : sudoku16_xor_panel_catalogue_scan 6 59136=true := by decide +kernel
private theorem verified29 : sudoku16_xor_panel_catalogue_scan 6 59200=true := by decide +kernel
private theorem verified30 : sudoku16_xor_panel_catalogue_scan 6 59264=true := by decide +kernel
private theorem verified31 : sudoku16_xor_panel_catalogue_scan 6 59328=true := by decide +kernel
theorem solution : sudoku16_xor_panel_catalogue_scan 11 57344=true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified0,verified1⟩),(Bool.and_eq_true_iff.mpr ⟨verified2,verified3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified4,verified5⟩),(Bool.and_eq_true_iff.mpr ⟨verified6,verified7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified8,verified9⟩),(Bool.and_eq_true_iff.mpr ⟨verified10,verified11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified12,verified13⟩),(Bool.and_eq_true_iff.mpr ⟨verified14,verified15⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified16,verified17⟩),(Bool.and_eq_true_iff.mpr ⟨verified18,verified19⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified20,verified21⟩),(Bool.and_eq_true_iff.mpr ⟨verified22,verified23⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified24,verified25⟩),(Bool.and_eq_true_iff.mpr ⟨verified26,verified27⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified28,verified29⟩),(Bool.and_eq_true_iff.mpr ⟨verified30,verified31⟩)⟩)⟩)⟩)⟩)
#print axioms solution
