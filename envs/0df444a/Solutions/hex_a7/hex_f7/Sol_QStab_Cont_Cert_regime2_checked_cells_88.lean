-- Prove2me | solution 1 for QStab.Cont.Cert.regime2_checked_cells_88
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T01:06:29.099538+00:00
-- url     : https://prove2.me/submissions/99397f0e-7e23-4df4-aa2a-baf8829de6e8

import Definitions.hex_d8.hex_81.Def_SymQStabRegime2CertificateData
open QStab.Cont.Cert.Iv

private theorem calc_cell_216_220 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 216 220 = true := by decide +kernel

private theorem calc_cell_220_224 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 220 224 = true := by decide +kernel

private theorem calc_cell_224_228 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 224 228 = true := by decide +kernel

private theorem calc_cell_228_232 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 228 232 = true := by decide +kernel

private theorem calc_cell_232_236 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 232 236 = true := by decide +kernel

private theorem calc_cell_236_240 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 236 240 = true := by decide +kernel

private theorem calc_cell_240_244 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 240 244 = true := by decide +kernel

private theorem calc_cell_244_248 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 244 248 = true := by decide +kernel

theorem solution :
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 216 220 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 220 224 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 224 228 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 228 232 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 232 236 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 236 240 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 240 244 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 244 248 = true) :=
  ⟨calc_cell_216_220, calc_cell_220_224, calc_cell_224_228, calc_cell_228_232, calc_cell_232_236, calc_cell_236_240, calc_cell_240_244, calc_cell_244_248⟩
