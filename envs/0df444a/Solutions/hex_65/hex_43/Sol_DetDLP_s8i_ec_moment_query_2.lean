-- Prove2me | solution 2 for DetDLP.s8i_ec_moment_query
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Bingsheng
-- created : 2026-11-24T14:02:43.179279+00:00
-- url     : https://prove2.me/submissions/5151d9a5-d0ba-4470-88b4-722d254e58a5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_44.hex_2c.Def_DetDLP_S8I_ECMomentGraph
import Definitions.hex_55.hex_68.Def_DetDLP_S8C_TagSpec
import Theorems.hex_0a.hex_fc.Thm_DetDLP_s8i_ec_moment_realizes

set_option autoImplicit false

open DetDLP

/--
Sketch of tag-2 (EC moment) Stage I query machines via `S8I.ECMoment.tagIntro`.
Child lemma `s8i_ec_moment_realizes` supplies the per-word `Realizes` obligations.
-/
theorem solution (h : DetDLP.S8C.GadgetLaws) : DetDLP.S8C.TagSpec [2] := by
  obtain ⟨make, port, L, hm, he, hR⟩ := s8i_ec_moment_realizes h
  exact DetDLP.S8I.ECMoment.tagIntro make port L hm he hR
