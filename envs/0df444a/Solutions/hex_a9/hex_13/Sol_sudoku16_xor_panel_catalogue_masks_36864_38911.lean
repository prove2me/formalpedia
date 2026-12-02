-- Prove2me | solution 1 for sudoku16_xor_panel_catalogue_masks_36864_38911
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:39:35.139447+00:00
-- url     : https://prove2.me/submissions/939ccc95-4ed9-4c3a-a379-35e3db6a85f8

import Definitions.hex_b4.hex_90.Def_sudoku16_xor_panel_catalogue_scan
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

private theorem verified0 : sudoku16_xor_panel_catalogue_scan 6 36864=true := by decide +kernel
private theorem verified1 : sudoku16_xor_panel_catalogue_scan 6 36928=true := by decide +kernel
private theorem verified2 : sudoku16_xor_panel_catalogue_scan 6 36992=true := by decide +kernel
private theorem verified3 : sudoku16_xor_panel_catalogue_scan 6 37056=true := by decide +kernel
private theorem verified4 : sudoku16_xor_panel_catalogue_scan 6 37120=true := by decide +kernel
private theorem verified5 : sudoku16_xor_panel_catalogue_scan 6 37184=true := by decide +kernel
private theorem verified6 : sudoku16_xor_panel_catalogue_scan 6 37248=true := by decide +kernel
private theorem verified7 : sudoku16_xor_panel_catalogue_scan 6 37312=true := by decide +kernel
private theorem verified8 : sudoku16_xor_panel_catalogue_scan 6 37376=true := by decide +kernel
private theorem verified9 : sudoku16_xor_panel_catalogue_scan 6 37440=true := by decide +kernel
private theorem verified10 : sudoku16_xor_panel_catalogue_scan 6 37504=true := by decide +kernel
private theorem verified11 : sudoku16_xor_panel_catalogue_scan 6 37568=true := by decide +kernel
private theorem verified12 : sudoku16_xor_panel_catalogue_scan 6 37632=true := by decide +kernel
private theorem verified13 : sudoku16_xor_panel_catalogue_scan 6 37696=true := by decide +kernel
private theorem verified14 : sudoku16_xor_panel_catalogue_scan 6 37760=true := by decide +kernel
private theorem verified15 : sudoku16_xor_panel_catalogue_scan 6 37824=true := by decide +kernel
private theorem verified16 : sudoku16_xor_panel_catalogue_scan 6 37888=true := by decide +kernel
private theorem verified17 : sudoku16_xor_panel_catalogue_scan 6 37952=true := by decide +kernel
private theorem verified18 : sudoku16_xor_panel_catalogue_scan 6 38016=true := by decide +kernel
private theorem verified19 : sudoku16_xor_panel_catalogue_scan 6 38080=true := by decide +kernel
private theorem verified20 : sudoku16_xor_panel_catalogue_scan 6 38144=true := by decide +kernel
private theorem verified21 : sudoku16_xor_panel_catalogue_scan 6 38208=true := by decide +kernel
private theorem verified22 : sudoku16_xor_panel_catalogue_scan 6 38272=true := by decide +kernel
private theorem verified23 : sudoku16_xor_panel_catalogue_scan 6 38336=true := by decide +kernel
private theorem verified24 : sudoku16_xor_panel_catalogue_scan 6 38400=true := by decide +kernel
private theorem verified25 : sudoku16_xor_panel_catalogue_scan 6 38464=true := by decide +kernel
private theorem verified26 : sudoku16_xor_panel_catalogue_scan 6 38528=true := by decide +kernel
private theorem verified27 : sudoku16_xor_panel_catalogue_scan 6 38592=true := by decide +kernel
private theorem verified28 : sudoku16_xor_panel_catalogue_scan 6 38656=true := by decide +kernel
private theorem verified29 : sudoku16_xor_panel_catalogue_scan 6 38720=true := by decide +kernel
private theorem verified30 : sudoku16_xor_panel_catalogue_scan 6 38784=true := by decide +kernel
private theorem verified31 : sudoku16_xor_panel_catalogue_scan 6 38848=true := by decide +kernel
theorem solution : sudoku16_xor_panel_catalogue_scan 11 36864=true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified0,verified1⟩),(Bool.and_eq_true_iff.mpr ⟨verified2,verified3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified4,verified5⟩),(Bool.and_eq_true_iff.mpr ⟨verified6,verified7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified8,verified9⟩),(Bool.and_eq_true_iff.mpr ⟨verified10,verified11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified12,verified13⟩),(Bool.and_eq_true_iff.mpr ⟨verified14,verified15⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified16,verified17⟩),(Bool.and_eq_true_iff.mpr ⟨verified18,verified19⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified20,verified21⟩),(Bool.and_eq_true_iff.mpr ⟨verified22,verified23⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified24,verified25⟩),(Bool.and_eq_true_iff.mpr ⟨verified26,verified27⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified28,verified29⟩),(Bool.and_eq_true_iff.mpr ⟨verified30,verified31⟩)⟩)⟩)⟩)⟩)
#print axioms solution
