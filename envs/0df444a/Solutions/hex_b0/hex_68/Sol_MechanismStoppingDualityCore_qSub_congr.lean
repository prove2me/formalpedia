-- Prove2me | solution 1 for MechanismStoppingDualityCore.qSub_congr
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:07:39.263489+00:00
-- url     : https://prove2.me/submissions/ccc3a56f-d268-44f9-8cbf-5fd3593ab0c5

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM
import Theorems.hex_77.hex_67.Thm_MechanismStoppingDualityCore_qAdd_congr
import Theorems.hex_2f.hex_83.Thm_MechanismStoppingDualityCore_qNeg_congr

open MechanismStoppingDualityCore

theorem solution {a a' b b' : RatQ} (ha : qEq a a') (hb : qEq b b') :
    qEq (qSub a b) (qSub a' b') :=
  qAdd_congr ha (qNeg_congr hb)
