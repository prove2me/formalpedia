-- Prove2me | solution 1 for QStab.Cert.Pair.pairBoxCert_M5
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-17T21:01:47.052666+00:00
-- url     : https://prove2.me/submissions/0ab4e149-ec46-4469-ab19-9a13bdcf1b82

import Definitions.hex_7a.hex_98.Def_QStab_Cert_Pair_LeafSound
import Definitions.hex_a4.hex_1a.Def_QStab_Cert_Pair_Glue_M5
import Definitions.hex_46.hex_52.Def_QStab_Stage2_Defs
import Definitions.hex_0b.hex_9d.Def_QStab_Stage2_PairReduction

set_option autoImplicit false

open QStab.Sec9 QStab.Cert.Pair

theorem solution : PairBoxCert cell5 :=
  pairBoxCert_of_good cell5 (cqB 5) (dB 5).1 (dB 5).2 (by simp [cell5, cqB])
    (by simp [cell5, cqB]) (by simp [cell5, cqB]) (by simp [cell5, dB]; norm_num)
    (by simp [cell5, dB]; norm_num) good_M5c1 good_M5c2 good_M5c3
