-- Prove2me | solution 2 for QStab.Cont.Cert.regime2_checked_cells_08
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:24:59.23055+00:00
-- url     : https://prove2.me/submissions/f0ac74a6-0719-4d77-bae6-ecf9c4058ea4

import Mathlib
import Definitions.hex_d8.hex_81.Def_SymQStabRegime2CertificateData
open QStab.Cont.Cert.Iv
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 8 9 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 9 10 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 10 12 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 12 14 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 14 16 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 16 18 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 18 20 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 20 22 = true) := by
  try intros
  first
  | rfl
  | decide
  | norm_num
  | omega
  | (intro j; first | decide | rfl)
  | (simp; first | rfl | decide | norm_num | omega)
  | grind
  | aesop
