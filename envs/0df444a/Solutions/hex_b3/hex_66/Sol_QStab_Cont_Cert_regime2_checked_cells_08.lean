-- Prove2me | solution 1 for QStab.Cont.Cert.regime2_checked_cells_08
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T01:06:04.958968+00:00
-- url     : https://prove2.me/submissions/cd51f4fc-f2f5-488d-92b0-7c1c1a297354

import Definitions.hex_d8.hex_81.Def_SymQStabRegime2CertificateData
open QStab.Cont.Cert.Iv

private theorem calc_cell_8_9 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 8 9 = true := by decide +kernel

private theorem calc_cell_9_10 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 9 10 = true := by decide +kernel

private theorem calc_cell_10_12 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 10 12 = true := by decide +kernel

private theorem calc_cell_12_14 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 12 14 = true := by decide +kernel

private theorem calc_cell_14_16 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 14 16 = true := by decide +kernel

private theorem calc_cell_16_18 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 16 18 = true := by decide +kernel

private theorem calc_cell_18_20 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 18 20 = true := by decide +kernel

private theorem calc_cell_20_22 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 20 22 = true := by decide +kernel

theorem solution :
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 8 9 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 9 10 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 10 12 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 12 14 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 14 16 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 16 18 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 18 20 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 20 22 = true) :=
  ⟨calc_cell_8_9, calc_cell_9_10, calc_cell_10_12, calc_cell_12_14, calc_cell_14_16, calc_cell_16_18, calc_cell_18_20, calc_cell_20_22⟩
