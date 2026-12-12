-- Prove2me | solution 1 for QStab.Cont.Cert.regime2_checked_cells_80
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T01:06:26.736861+00:00
-- url     : https://prove2.me/submissions/6969ecfe-dd8f-4065-94fe-6229eca50d2a

import Definitions.hex_d8.hex_81.Def_SymQStabRegime2CertificateData
open QStab.Cont.Cert.Iv

private theorem calc_cell_184_188 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 184 188 = true := by decide +kernel

private theorem calc_cell_188_192 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 188 192 = true := by decide +kernel

private theorem calc_cell_192_196 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 192 196 = true := by decide +kernel

private theorem calc_cell_196_200 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 196 200 = true := by decide +kernel

private theorem calc_cell_200_204 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 200 204 = true := by decide +kernel

private theorem calc_cell_204_208 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 204 208 = true := by decide +kernel

private theorem calc_cell_208_212 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 208 212 = true := by decide +kernel

private theorem calc_cell_212_216 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 212 216 = true := by decide +kernel

theorem solution :
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 184 188 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 188 192 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 192 196 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 196 200 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 200 204 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 204 208 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 208 212 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 212 216 = true) :=
  ⟨calc_cell_184_188, calc_cell_188_192, calc_cell_192_196, calc_cell_196_200, calc_cell_200_204, calc_cell_204_208, calc_cell_208_212, calc_cell_212_216⟩
