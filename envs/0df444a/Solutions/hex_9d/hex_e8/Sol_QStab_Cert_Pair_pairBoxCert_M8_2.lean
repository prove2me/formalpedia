-- Prove2me | solution 2 for QStab.Cert.Pair.pairBoxCert_M8
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-17T22:03:52.972489+00:00
-- url     : https://prove2.me/submissions/81ca7949-e86c-4ee0-abbe-d107fc2b7715

import Theorems.hex_4d.hex_ca.Thm_QStab_Cert_Pair_good_M8c1
import Theorems.hex_79.hex_d8.Thm_QStab_Cert_Pair_good_M8c2
import Theorems.hex_47.hex_29.Thm_QStab_Cert_Pair_good_M8c3
import Definitions.hex_7a.hex_98.Def_QStab_Cert_Pair_LeafSound
import Definitions.hex_46.hex_52.Def_QStab_Stage2_Defs
import Definitions.hex_0b.hex_9d.Def_QStab_Stage2_PairReduction

set_option autoImplicit false

open QStab.Sec9 QStab.Cert.Pair

theorem solution : PairBoxCert cell8 :=
  pairBoxCert_of_good cell8 (cqB 8) (dB 8).1 (dB 8).2 (by simp [cell8, cqB])
    (by simp [cell8, cqB]) (by simp [cell8, cqB]) (by simp [cell8, dB]; norm_num)
    (by simp [cell8, dB]; norm_num) good_M8c1 good_M8c2 good_M8c3
