-- Prove2me | solution 1 for QStab.Cont.Cert.regime2_checked_cells_32
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T01:06:11.755809+00:00
-- url     : https://prove2.me/submissions/8261032f-e9bd-4f26-9cbe-1e978a922c05

import Definitions.hex_d8.hex_81.Def_SymQStabRegime2CertificateData
open QStab.Cont.Cert.Iv

private theorem calc_cell_54_56 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 54 56 = true := by decide +kernel

private theorem calc_cell_56_58 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 56 58 = true := by decide +kernel

private theorem calc_cell_58_60 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 58 60 = true := by decide +kernel

private theorem calc_cell_60_62 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 60 62 = true := by decide +kernel

private theorem calc_cell_62_64 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 62 64 = true := by decide +kernel

private theorem calc_cell_64_66 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 64 66 = true := by decide +kernel

private theorem calc_cell_66_68 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 66 68 = true := by decide +kernel

private theorem calc_cell_68_70 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 68 70 = true := by decide +kernel

theorem solution :
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 54 56 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 56 58 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 58 60 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 60 62 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 62 64 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 64 66 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 66 68 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 68 70 = true) :=
  ⟨calc_cell_54_56, calc_cell_56_58, calc_cell_58_60, calc_cell_60_62, calc_cell_62_64, calc_cell_64_66, calc_cell_66_68, calc_cell_68_70⟩
