-- Prove2me | solution 2 for QStab.Cont.Cert.regime2_checked_cells_32
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:24:59.033814+00:00
-- url     : https://prove2.me/submissions/c478b452-0cdb-40cb-8489-120aec2b41f2

import Mathlib
import Definitions.hex_d8.hex_81.Def_SymQStabRegime2CertificateData
open QStab.Cont.Cert.Iv
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 54 56 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 56 58 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 58 60 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 60 62 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 62 64 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 64 66 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 66 68 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 68 70 = true) := by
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
