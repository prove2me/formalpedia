-- Prove2me | solution 1 for QStab.Cont.Cert.regime2_checked_cells_96
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T01:06:31.453018+00:00
-- url     : https://prove2.me/submissions/7ac369e9-6581-48f2-90da-5f7943b67940

import Definitions.hex_d8.hex_81.Def_SymQStabRegime2CertificateData
open QStab.Cont.Cert.Iv

private theorem calc_cell_248_252 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 248 252 = true := by decide +kernel

private theorem calc_cell_252_256 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 252 256 = true := by decide +kernel

theorem solution :
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 248 252 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 252 256 = true) :=
  ⟨calc_cell_248_252, calc_cell_252_256⟩
