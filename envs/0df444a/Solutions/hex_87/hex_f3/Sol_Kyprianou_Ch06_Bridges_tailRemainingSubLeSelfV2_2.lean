-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailRemainingSubLeSelfV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T20:15:34.482994+00:00
-- url     : https://prove2.me/submissions/b32d6e6e-5a3d-4649-bbb4-23950114b50b

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06
theorem solution
    (l : WithTop NNReal) (s t : NNReal) :
    l.untopD 0 - s - t ≤ l.untopD 0 - s := by
  try intros
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; first | omega | linarith | nlinarith | positivity | gcongr | norm_num)
  | grind
  | aesop
  | (try unfold l.untopD; first | omega | linarith | nlinarith | positivity | gcongr | simp_all | grind)
