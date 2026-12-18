-- Prove2me | solution 1 for QStab.Cert.Pair.pairBoxCert_M0
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-17T21:01:07.904014+00:00
-- url     : https://prove2.me/submissions/57358cd0-8787-4da7-962c-9c1459c52926

import Definitions.hex_7a.hex_98.Def_QStab_Cert_Pair_LeafSound
import Definitions.hex_44.hex_03.Def_QStab_Cert_Pair_Glue_M0
import Definitions.hex_46.hex_52.Def_QStab_Stage2_Defs
import Definitions.hex_0b.hex_9d.Def_QStab_Stage2_PairReduction

set_option autoImplicit false

open QStab.Sec9 QStab.Cert.Pair

theorem solution : PairBoxCert cell0 :=
  pairBoxCert_of_good cell0 (cqB 0) (dB 0).1 (dB 0).2 (by simp [cell0, cqB])
    (by simp [cell0, cqB]) (by simp [cell0, cqB]) (by simp [cell0, dB]; norm_num)
    (by simp [cell0, dB]; norm_num) good_M0c1 good_M0c2 good_M0c3
