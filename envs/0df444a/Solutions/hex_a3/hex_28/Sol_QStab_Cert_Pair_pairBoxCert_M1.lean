-- Prove2me | solution 1 for QStab.Cert.Pair.pairBoxCert_M1
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-17T21:01:43.849271+00:00
-- url     : https://prove2.me/submissions/74201469-737e-4f76-97b3-3162cbf49f51

import Definitions.hex_7a.hex_98.Def_QStab_Cert_Pair_LeafSound
import Definitions.hex_d1.hex_54.Def_QStab_Cert_Pair_Glue_M1
import Definitions.hex_46.hex_52.Def_QStab_Stage2_Defs
import Definitions.hex_0b.hex_9d.Def_QStab_Stage2_PairReduction

set_option autoImplicit false

open QStab.Sec9 QStab.Cert.Pair

theorem solution : PairBoxCert cell1 :=
  pairBoxCert_of_good cell1 (cqB 1) (dB 1).1 (dB 1).2 (by simp [cell1, cqB])
    (by simp [cell1, cqB]) (by simp [cell1, cqB]) (by simp [cell1, dB]; norm_num)
    (by simp [cell1, dB]; norm_num) good_M1c1 good_M1c2 good_M1c3
