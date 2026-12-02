-- Prove2me | solution 1 for sudoku16_xor_panel_catalogue_masks_26624_28671
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:28:48.126611+00:00
-- url     : https://prove2.me/submissions/8bc40d92-fc71-45bd-b6c5-3f1350bd4f4d

import Definitions.hex_b4.hex_90.Def_sudoku16_xor_panel_catalogue_scan
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

private theorem verified0 : sudoku16_xor_panel_catalogue_scan 6 26624=true := by decide +kernel
private theorem verified1 : sudoku16_xor_panel_catalogue_scan 6 26688=true := by decide +kernel
private theorem verified2 : sudoku16_xor_panel_catalogue_scan 6 26752=true := by decide +kernel
private theorem verified3 : sudoku16_xor_panel_catalogue_scan 6 26816=true := by decide +kernel
private theorem verified4 : sudoku16_xor_panel_catalogue_scan 6 26880=true := by decide +kernel
private theorem verified5 : sudoku16_xor_panel_catalogue_scan 6 26944=true := by decide +kernel
private theorem verified6 : sudoku16_xor_panel_catalogue_scan 6 27008=true := by decide +kernel
private theorem verified7 : sudoku16_xor_panel_catalogue_scan 6 27072=true := by decide +kernel
private theorem verified8 : sudoku16_xor_panel_catalogue_scan 6 27136=true := by decide +kernel
private theorem verified9 : sudoku16_xor_panel_catalogue_scan 6 27200=true := by decide +kernel
private theorem verified10 : sudoku16_xor_panel_catalogue_scan 6 27264=true := by decide +kernel
private theorem verified11 : sudoku16_xor_panel_catalogue_scan 6 27328=true := by decide +kernel
private theorem verified12 : sudoku16_xor_panel_catalogue_scan 6 27392=true := by decide +kernel
private theorem verified13 : sudoku16_xor_panel_catalogue_scan 6 27456=true := by decide +kernel
private theorem verified14 : sudoku16_xor_panel_catalogue_scan 6 27520=true := by decide +kernel
private theorem verified15 : sudoku16_xor_panel_catalogue_scan 6 27584=true := by decide +kernel
private theorem verified16 : sudoku16_xor_panel_catalogue_scan 6 27648=true := by decide +kernel
private theorem verified17 : sudoku16_xor_panel_catalogue_scan 6 27712=true := by decide +kernel
private theorem verified18 : sudoku16_xor_panel_catalogue_scan 6 27776=true := by decide +kernel
private theorem verified19 : sudoku16_xor_panel_catalogue_scan 6 27840=true := by decide +kernel
private theorem verified20 : sudoku16_xor_panel_catalogue_scan 6 27904=true := by decide +kernel
private theorem verified21 : sudoku16_xor_panel_catalogue_scan 6 27968=true := by decide +kernel
private theorem verified22 : sudoku16_xor_panel_catalogue_scan 6 28032=true := by decide +kernel
private theorem verified23 : sudoku16_xor_panel_catalogue_scan 6 28096=true := by decide +kernel
private theorem verified24 : sudoku16_xor_panel_catalogue_scan 6 28160=true := by decide +kernel
private theorem verified25 : sudoku16_xor_panel_catalogue_scan 6 28224=true := by decide +kernel
private theorem verified26 : sudoku16_xor_panel_catalogue_scan 6 28288=true := by decide +kernel
private theorem verified27 : sudoku16_xor_panel_catalogue_scan 6 28352=true := by decide +kernel
private theorem verified28 : sudoku16_xor_panel_catalogue_scan 6 28416=true := by decide +kernel
private theorem verified29 : sudoku16_xor_panel_catalogue_scan 6 28480=true := by decide +kernel
private theorem verified30 : sudoku16_xor_panel_catalogue_scan 6 28544=true := by decide +kernel
private theorem verified31 : sudoku16_xor_panel_catalogue_scan 6 28608=true := by decide +kernel
theorem solution : sudoku16_xor_panel_catalogue_scan 11 26624=true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified0,verified1⟩),(Bool.and_eq_true_iff.mpr ⟨verified2,verified3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified4,verified5⟩),(Bool.and_eq_true_iff.mpr ⟨verified6,verified7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified8,verified9⟩),(Bool.and_eq_true_iff.mpr ⟨verified10,verified11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified12,verified13⟩),(Bool.and_eq_true_iff.mpr ⟨verified14,verified15⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified16,verified17⟩),(Bool.and_eq_true_iff.mpr ⟨verified18,verified19⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified20,verified21⟩),(Bool.and_eq_true_iff.mpr ⟨verified22,verified23⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified24,verified25⟩),(Bool.and_eq_true_iff.mpr ⟨verified26,verified27⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified28,verified29⟩),(Bool.and_eq_true_iff.mpr ⟨verified30,verified31⟩)⟩)⟩)⟩)⟩)
#print axioms solution
