-- Prove2me | solution 1 for GlobalTheory.FlagZ.Univ.isTaut_univFlag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:36:56.765652+00:00
-- url     : https://prove2.me/submissions/aec70708-71d4-4c97-96c4-a86d9befcc28

import Mathlib
import Definitions.hex_12.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StalkStepMono
import Definitions.hex_60.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMulApplyEqZeroOfMinor
import Definitions.hex_4c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchubertCellOpenImmersion
import Definitions.hex_3d.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPointInSomeCell
import Definitions.hex_1e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqFlagPtOfIsLocalRing
import Definitions.hex_7a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColSec
import Definitions.hex_0c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalFlagUniversalStatement
import Definitions.hex_9c.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalSubbundleRankStatement
import Definitions.hex_7c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoInclLastStatement
import Definitions.hex_0a.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackFlagSectionsFrame
import Definitions.hex_c7.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyLiftExists
import Theorems.hex_32.hex_af.Thm_GlobalTheory_T_pullback_flag_sections_frame


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.Univ
open GlobalTheory.QCoh (freeModule)
noncomputable section
open GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.Univ
namespace GlobalTheory.FlagZ.Univ
theorem _root_.solution (ι : Type) [Fintype ι] (N : ℕ) : GlobalTheory.FlagZ.Taut.IsTaut ι N (univFlag ι N) :=
  fun A _ g a l => GlobalTheory.T.pullback_flag_sections_frame ι N A g a l
end GlobalTheory.FlagZ.Univ
