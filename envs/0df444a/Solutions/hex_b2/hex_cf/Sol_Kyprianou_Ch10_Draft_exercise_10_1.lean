-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.exercise_10_1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T18:46:53.74885+00:00
-- url     : https://prove2.me/submissions/41680b1c-fe56-4849-bedb-789b8a3322e3

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Theorems.hex_32.hex_3f.Thm_Kyprianou_Ch10_Draft_exercise_10_1_i
import Theorems.hex_d4.hex_5c.Thm_Kyprianou_Ch10_Draft_exercise_10_1_ii

set_option autoImplicit false
open Kyprianou.Ch10

theorem solution : Kyprianou.Ch10.StageD1Certificates.certExercise10_1 := by
  intro Ω m Y T c rate F hB hM hCd hY hc hr hF hF0 hSub hψ x hx
  exact ⟨Kyprianou.Ch10.Draft.exercise_10_1_i Ω m Y T c rate F hB hM hCd hY hc hr hF hF0 hSub hψ x hx,
    Kyprianou.Ch10.Draft.exercise_10_1_ii Ω m Y T c rate F hB hM hCd hY hc hr hF hF0 hSub hψ x hx⟩
