-- Prove2me | solution 1 for sudoku16_xor_panel_catalogue_masks_51200_53247
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:59:31.848679+00:00
-- url     : https://prove2.me/submissions/c8751e53-d57a-4367-8cb4-5c55c6150804

import Definitions.hex_b4.hex_90.Def_sudoku16_xor_panel_catalogue_scan
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

private theorem verified0 : sudoku16_xor_panel_catalogue_scan 6 51200=true := by decide +kernel
private theorem verified1 : sudoku16_xor_panel_catalogue_scan 6 51264=true := by decide +kernel
private theorem verified2 : sudoku16_xor_panel_catalogue_scan 6 51328=true := by decide +kernel
private theorem verified3 : sudoku16_xor_panel_catalogue_scan 6 51392=true := by decide +kernel
private theorem verified4 : sudoku16_xor_panel_catalogue_scan 6 51456=true := by decide +kernel
private theorem verified5 : sudoku16_xor_panel_catalogue_scan 6 51520=true := by decide +kernel
private theorem verified6 : sudoku16_xor_panel_catalogue_scan 6 51584=true := by decide +kernel
private theorem verified7 : sudoku16_xor_panel_catalogue_scan 6 51648=true := by decide +kernel
private theorem verified8 : sudoku16_xor_panel_catalogue_scan 6 51712=true := by decide +kernel
private theorem verified9 : sudoku16_xor_panel_catalogue_scan 6 51776=true := by decide +kernel
private theorem verified10 : sudoku16_xor_panel_catalogue_scan 6 51840=true := by decide +kernel
private theorem verified11 : sudoku16_xor_panel_catalogue_scan 6 51904=true := by decide +kernel
private theorem verified12 : sudoku16_xor_panel_catalogue_scan 6 51968=true := by decide +kernel
private theorem verified13 : sudoku16_xor_panel_catalogue_scan 6 52032=true := by decide +kernel
private theorem verified14 : sudoku16_xor_panel_catalogue_scan 6 52096=true := by decide +kernel
private theorem verified15 : sudoku16_xor_panel_catalogue_scan 6 52160=true := by decide +kernel
private theorem verified16 : sudoku16_xor_panel_catalogue_scan 6 52224=true := by decide +kernel
private theorem verified17 : sudoku16_xor_panel_catalogue_scan 6 52288=true := by decide +kernel
private theorem verified18 : sudoku16_xor_panel_catalogue_scan 6 52352=true := by decide +kernel
private theorem verified19 : sudoku16_xor_panel_catalogue_scan 6 52416=true := by decide +kernel
private theorem verified20 : sudoku16_xor_panel_catalogue_scan 6 52480=true := by decide +kernel
private theorem verified21 : sudoku16_xor_panel_catalogue_scan 6 52544=true := by decide +kernel
private theorem verified22 : sudoku16_xor_panel_catalogue_scan 6 52608=true := by decide +kernel
private theorem verified23 : sudoku16_xor_panel_catalogue_scan 6 52672=true := by decide +kernel
private theorem verified24 : sudoku16_xor_panel_catalogue_scan 6 52736=true := by decide +kernel
private theorem verified25 : sudoku16_xor_panel_catalogue_scan 6 52800=true := by decide +kernel
private theorem verified26 : sudoku16_xor_panel_catalogue_scan 6 52864=true := by decide +kernel
private theorem verified27 : sudoku16_xor_panel_catalogue_scan 6 52928=true := by decide +kernel
private theorem verified28 : sudoku16_xor_panel_catalogue_scan 6 52992=true := by decide +kernel
private theorem verified29 : sudoku16_xor_panel_catalogue_scan 6 53056=true := by decide +kernel
private theorem verified30 : sudoku16_xor_panel_catalogue_scan 6 53120=true := by decide +kernel
private theorem verified31 : sudoku16_xor_panel_catalogue_scan 6 53184=true := by decide +kernel
theorem solution : sudoku16_xor_panel_catalogue_scan 11 51200=true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified0,verified1⟩),(Bool.and_eq_true_iff.mpr ⟨verified2,verified3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified4,verified5⟩),(Bool.and_eq_true_iff.mpr ⟨verified6,verified7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified8,verified9⟩),(Bool.and_eq_true_iff.mpr ⟨verified10,verified11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified12,verified13⟩),(Bool.and_eq_true_iff.mpr ⟨verified14,verified15⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified16,verified17⟩),(Bool.and_eq_true_iff.mpr ⟨verified18,verified19⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified20,verified21⟩),(Bool.and_eq_true_iff.mpr ⟨verified22,verified23⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified24,verified25⟩),(Bool.and_eq_true_iff.mpr ⟨verified26,verified27⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified28,verified29⟩),(Bool.and_eq_true_iff.mpr ⟨verified30,verified31⟩)⟩)⟩)⟩)⟩)
#print axioms solution
