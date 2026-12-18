-- Prove2me | solution 1 for QStab.Cert.Pair.pairBoxCert_M2
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-17T21:38:39.266804+00:00
-- url     : https://prove2.me/submissions/0a3eb8f3-3d49-4585-8796-4e901f7948b1

import Definitions.hex_a5.hex_f3.Def_QStab_Cert_Pair_Cell_M2

set_option autoImplicit false

open QStab.Sec9 QStab.Cert.Pair

theorem solution : PairBoxCert cell2 :=
  QStab.Cert.Pair.pairBoxCert_M2
