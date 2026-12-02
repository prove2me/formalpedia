-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.tcoordSelf_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:03:35.558266+00:00
-- url     : https://prove2.me/submissions/692c0970-154f-4296-b0a1-ee3a3347c25b

import Definitions.hex_66.hex_7a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieValL
import Definitions.hex_5b.hex_bf.Def_Formalism_LocalToGlobal_CharacterGerms_UncurryLogConstantCoeff
import Definitions.hex_c3.hex_3d.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieP_TCoord
import Theorems.hex_5f.hex_8b.Thm_Formalism_L2_FormalSeriesBounds_TCoord_tcoord_gen
import Theorems.hex_92.hex_78.Thm_Formalism_L2_FormalSeriesBounds_SelfConjugateGermZero_exS_lg
import Theorems.hex_72.hex_6c.Thm_Formalism_L2_FormalSeriesBounds_SelfConjugateGermZero_lawS_const
import Theorems.hex_e2.hex_50.Thm_Formalism_L2_FormalSeriesBounds_SelfConjugateGermZero_lawS_int
import Theorems.hex_a6.hex_96.Thm_Formalism_L2_FormalSeriesBounds_SelfConjugateGermZero_lgS_add
import Theorems.hex_38.hex_5f.Thm_Formalism_L2_FormalSeriesBounds_SelfConjugateGermZero_lgS_lin
import Theorems.hex_8e.hex_86.Thm_Formalism_L2_FormalSeriesBounds_SelfConjugateGermZero_sat_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution : TCoordSelfSt := by
  unfold TCoordSelfSt AllSelf
  intro C _ _ V O _ _ dd Y d _ I0 _ p H
  exact TCoord.tcoord_gen (Y.rawSelf p) (SelfConjugateGermZero.lawS Y) (SelfConjugateGermZero.lawS_const Y) (SelfConjugateGermZero.lawS_int Y) (SelfConjugateGermZero.lgS_add Y p)
    (SelfConjugateGermZero.lgS_lin Y p) (SelfConjugateGermZero.exS_lg Y p) (SelfConjugateGermZero.sat_self Y p) H
end Formalism.L2.FormalSeriesBounds
