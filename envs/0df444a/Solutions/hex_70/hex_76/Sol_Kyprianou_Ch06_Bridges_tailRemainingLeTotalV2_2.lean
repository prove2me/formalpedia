-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailRemainingLeTotalV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T20:15:13.471609+00:00
-- url     : https://prove2.me/submissions/f7251a46-a62b-419f-ad74-d2797aca8cd9

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06
theorem solution
    (l : WithTop NNReal) (s : NNReal) :
    l.untopD 0 - s ≤ l.untopD 0 := by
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
