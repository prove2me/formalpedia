-- Prove2me | solution 1 for sudoku16_xor_panel_catalogue_masks_24576_26623
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:23:49.313514+00:00
-- url     : https://prove2.me/submissions/0007c416-6e80-4f27-bbe8-e6567b790267

import Definitions.hex_b4.hex_90.Def_sudoku16_xor_panel_catalogue_scan
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

private theorem verified0 : sudoku16_xor_panel_catalogue_scan 6 24576=true := by decide +kernel
private theorem verified1 : sudoku16_xor_panel_catalogue_scan 6 24640=true := by decide +kernel
private theorem verified2 : sudoku16_xor_panel_catalogue_scan 6 24704=true := by decide +kernel
private theorem verified3 : sudoku16_xor_panel_catalogue_scan 6 24768=true := by decide +kernel
private theorem verified4 : sudoku16_xor_panel_catalogue_scan 6 24832=true := by decide +kernel
private theorem verified5 : sudoku16_xor_panel_catalogue_scan 6 24896=true := by decide +kernel
private theorem verified6 : sudoku16_xor_panel_catalogue_scan 6 24960=true := by decide +kernel
private theorem verified7 : sudoku16_xor_panel_catalogue_scan 6 25024=true := by decide +kernel
private theorem verified8 : sudoku16_xor_panel_catalogue_scan 6 25088=true := by decide +kernel
private theorem verified9 : sudoku16_xor_panel_catalogue_scan 6 25152=true := by decide +kernel
private theorem verified10 : sudoku16_xor_panel_catalogue_scan 6 25216=true := by decide +kernel
private theorem verified11 : sudoku16_xor_panel_catalogue_scan 6 25280=true := by decide +kernel
private theorem verified12 : sudoku16_xor_panel_catalogue_scan 6 25344=true := by decide +kernel
private theorem verified13 : sudoku16_xor_panel_catalogue_scan 6 25408=true := by decide +kernel
private theorem verified14 : sudoku16_xor_panel_catalogue_scan 6 25472=true := by decide +kernel
private theorem verified15 : sudoku16_xor_panel_catalogue_scan 6 25536=true := by decide +kernel
private theorem verified16 : sudoku16_xor_panel_catalogue_scan 6 25600=true := by decide +kernel
private theorem verified17 : sudoku16_xor_panel_catalogue_scan 6 25664=true := by decide +kernel
private theorem verified18 : sudoku16_xor_panel_catalogue_scan 6 25728=true := by decide +kernel
private theorem verified19 : sudoku16_xor_panel_catalogue_scan 6 25792=true := by decide +kernel
private theorem verified20 : sudoku16_xor_panel_catalogue_scan 6 25856=true := by decide +kernel
private theorem verified21 : sudoku16_xor_panel_catalogue_scan 6 25920=true := by decide +kernel
private theorem verified22 : sudoku16_xor_panel_catalogue_scan 6 25984=true := by decide +kernel
private theorem verified23 : sudoku16_xor_panel_catalogue_scan 6 26048=true := by decide +kernel
private theorem verified24 : sudoku16_xor_panel_catalogue_scan 6 26112=true := by decide +kernel
private theorem verified25 : sudoku16_xor_panel_catalogue_scan 6 26176=true := by decide +kernel
private theorem verified26 : sudoku16_xor_panel_catalogue_scan 6 26240=true := by decide +kernel
private theorem verified27 : sudoku16_xor_panel_catalogue_scan 6 26304=true := by decide +kernel
private theorem verified28 : sudoku16_xor_panel_catalogue_scan 6 26368=true := by decide +kernel
private theorem verified29 : sudoku16_xor_panel_catalogue_scan 6 26432=true := by decide +kernel
private theorem verified30 : sudoku16_xor_panel_catalogue_scan 6 26496=true := by decide +kernel
private theorem verified31 : sudoku16_xor_panel_catalogue_scan 6 26560=true := by decide +kernel
theorem solution : sudoku16_xor_panel_catalogue_scan 11 24576=true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified0,verified1⟩),(Bool.and_eq_true_iff.mpr ⟨verified2,verified3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified4,verified5⟩),(Bool.and_eq_true_iff.mpr ⟨verified6,verified7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified8,verified9⟩),(Bool.and_eq_true_iff.mpr ⟨verified10,verified11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified12,verified13⟩),(Bool.and_eq_true_iff.mpr ⟨verified14,verified15⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified16,verified17⟩),(Bool.and_eq_true_iff.mpr ⟨verified18,verified19⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified20,verified21⟩),(Bool.and_eq_true_iff.mpr ⟨verified22,verified23⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified24,verified25⟩),(Bool.and_eq_true_iff.mpr ⟨verified26,verified27⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified28,verified29⟩),(Bool.and_eq_true_iff.mpr ⟨verified30,verified31⟩)⟩)⟩)⟩)⟩)
#print axioms solution
