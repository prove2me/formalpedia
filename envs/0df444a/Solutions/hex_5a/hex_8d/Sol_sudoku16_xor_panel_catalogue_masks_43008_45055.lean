-- Prove2me | solution 1 for sudoku16_xor_panel_catalogue_masks_43008_45055
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:45:46.009942+00:00
-- url     : https://prove2.me/submissions/1815462d-2d9b-4773-8eb2-154464e9eb9e

import Definitions.hex_b4.hex_90.Def_sudoku16_xor_panel_catalogue_scan
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

private theorem verified0 : sudoku16_xor_panel_catalogue_scan 6 43008=true := by decide +kernel
private theorem verified1 : sudoku16_xor_panel_catalogue_scan 6 43072=true := by decide +kernel
private theorem verified2 : sudoku16_xor_panel_catalogue_scan 6 43136=true := by decide +kernel
private theorem verified3 : sudoku16_xor_panel_catalogue_scan 6 43200=true := by decide +kernel
private theorem verified4 : sudoku16_xor_panel_catalogue_scan 6 43264=true := by decide +kernel
private theorem verified5 : sudoku16_xor_panel_catalogue_scan 6 43328=true := by decide +kernel
private theorem verified6 : sudoku16_xor_panel_catalogue_scan 6 43392=true := by decide +kernel
private theorem verified7 : sudoku16_xor_panel_catalogue_scan 6 43456=true := by decide +kernel
private theorem verified8 : sudoku16_xor_panel_catalogue_scan 6 43520=true := by decide +kernel
private theorem verified9 : sudoku16_xor_panel_catalogue_scan 6 43584=true := by decide +kernel
private theorem verified10 : sudoku16_xor_panel_catalogue_scan 6 43648=true := by decide +kernel
private theorem verified11 : sudoku16_xor_panel_catalogue_scan 6 43712=true := by decide +kernel
private theorem verified12 : sudoku16_xor_panel_catalogue_scan 6 43776=true := by decide +kernel
private theorem verified13 : sudoku16_xor_panel_catalogue_scan 6 43840=true := by decide +kernel
private theorem verified14 : sudoku16_xor_panel_catalogue_scan 6 43904=true := by decide +kernel
private theorem verified15 : sudoku16_xor_panel_catalogue_scan 6 43968=true := by decide +kernel
private theorem verified16 : sudoku16_xor_panel_catalogue_scan 6 44032=true := by decide +kernel
private theorem verified17 : sudoku16_xor_panel_catalogue_scan 6 44096=true := by decide +kernel
private theorem verified18 : sudoku16_xor_panel_catalogue_scan 6 44160=true := by decide +kernel
private theorem verified19 : sudoku16_xor_panel_catalogue_scan 6 44224=true := by decide +kernel
private theorem verified20 : sudoku16_xor_panel_catalogue_scan 6 44288=true := by decide +kernel
private theorem verified21 : sudoku16_xor_panel_catalogue_scan 6 44352=true := by decide +kernel
private theorem verified22 : sudoku16_xor_panel_catalogue_scan 6 44416=true := by decide +kernel
private theorem verified23 : sudoku16_xor_panel_catalogue_scan 6 44480=true := by decide +kernel
private theorem verified24 : sudoku16_xor_panel_catalogue_scan 6 44544=true := by decide +kernel
private theorem verified25 : sudoku16_xor_panel_catalogue_scan 6 44608=true := by decide +kernel
private theorem verified26 : sudoku16_xor_panel_catalogue_scan 6 44672=true := by decide +kernel
private theorem verified27 : sudoku16_xor_panel_catalogue_scan 6 44736=true := by decide +kernel
private theorem verified28 : sudoku16_xor_panel_catalogue_scan 6 44800=true := by decide +kernel
private theorem verified29 : sudoku16_xor_panel_catalogue_scan 6 44864=true := by decide +kernel
private theorem verified30 : sudoku16_xor_panel_catalogue_scan 6 44928=true := by decide +kernel
private theorem verified31 : sudoku16_xor_panel_catalogue_scan 6 44992=true := by decide +kernel
theorem solution : sudoku16_xor_panel_catalogue_scan 11 43008=true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified0,verified1⟩),(Bool.and_eq_true_iff.mpr ⟨verified2,verified3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified4,verified5⟩),(Bool.and_eq_true_iff.mpr ⟨verified6,verified7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified8,verified9⟩),(Bool.and_eq_true_iff.mpr ⟨verified10,verified11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified12,verified13⟩),(Bool.and_eq_true_iff.mpr ⟨verified14,verified15⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified16,verified17⟩),(Bool.and_eq_true_iff.mpr ⟨verified18,verified19⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified20,verified21⟩),(Bool.and_eq_true_iff.mpr ⟨verified22,verified23⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified24,verified25⟩),(Bool.and_eq_true_iff.mpr ⟨verified26,verified27⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified28,verified29⟩),(Bool.and_eq_true_iff.mpr ⟨verified30,verified31⟩)⟩)⟩)⟩)⟩)
#print axioms solution
