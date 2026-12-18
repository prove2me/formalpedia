-- Prove2me | solution 1 for QStab.Cert.Pair.pairBoxCert_M8
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-17T21:58:53.09517+00:00
-- url     : https://prove2.me/submissions/af104d61-60d9-45d4-a7ae-4b363c71cf03

import Definitions.hex_fb.hex_f8.Def_QStab_Cert_Pair_Cell_M8

set_option autoImplicit false

open QStab.Sec9 QStab.Cert.Pair

theorem solution : PairBoxCert cell8 :=
  QStab.Cert.Pair.pairBoxCert_M8
