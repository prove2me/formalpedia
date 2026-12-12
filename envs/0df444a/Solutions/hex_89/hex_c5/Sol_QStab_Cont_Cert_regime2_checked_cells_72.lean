-- Prove2me | solution 1 for QStab.Cont.Cert.regime2_checked_cells_72
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T01:06:24.2783+00:00
-- url     : https://prove2.me/submissions/df799ce5-97a5-4244-913f-a644420b8a66

import Definitions.hex_d8.hex_81.Def_SymQStabRegime2CertificateData
open QStab.Cont.Cert.Iv

private theorem calc_cell_152_156 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 152 156 = true := by decide +kernel

private theorem calc_cell_156_160 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 156 160 = true := by decide +kernel

private theorem calc_cell_160_164 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 160 164 = true := by decide +kernel

private theorem calc_cell_164_168 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 164 168 = true := by decide +kernel

private theorem calc_cell_168_172 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 168 172 = true := by decide +kernel

private theorem calc_cell_172_176 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 172 176 = true := by decide +kernel

private theorem calc_cell_176_180 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 176 180 = true := by decide +kernel

private theorem calc_cell_180_184 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 180 184 = true := by decide +kernel

theorem solution :
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 152 156 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 156 160 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 160 164 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 164 168 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 168 172 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 172 176 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 176 180 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 180 184 = true) :=
  ⟨calc_cell_152_156, calc_cell_156_160, calc_cell_160_164, calc_cell_164_168, calc_cell_168_172, calc_cell_172_176, calc_cell_176_180, calc_cell_180_184⟩
