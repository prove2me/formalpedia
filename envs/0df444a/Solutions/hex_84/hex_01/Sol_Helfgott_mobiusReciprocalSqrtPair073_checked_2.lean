-- Prove2me | solution 2 for Helfgott.mobiusReciprocalSqrtPair073_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T12:06:10.075732+00:00
-- url     : https://prove2.me/submissions/c47cf780-fcd5-45f6-94c9-1eed3ba4a9ef

import Mathlib
import Definitions.hex_d6.hex_6e.Def_Helfgott_MobiusFiniteTable1200001
import Definitions.hex_53.hex_b2.Def_Helfgott_MobiusReciprocalTable1200001_Part18
import Definitions.hex_fe.hex_e2.Def_Helfgott_MobiusReciprocalSqrtCertificate
open Helfgott
open Helfgott
set_option maxRecDepth 50000
theorem solution : mobiusReciprocalSqrtTreeCheck (mobiusTreeValue 16 mobiusTable1200001) 1000000000000 1200001 9 1196032 (MobiusReciprocalTree.branch mobiusReciprocal1200001Block146 (MobiusReciprocalTree.leaf (-119400916) (-119400916) 0 0)) = true := by
  try intros
  first
  | rfl
  | decide
  | norm_num
  | simp
  | (dsimp only; first | rfl | decide | norm_num | simp)
  | omega
  | grind
  | aesop
