-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BlockCounting.ccU_rv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:51:35.477097+00:00
-- url     : https://prove2.me/submissions/80fb1381-c306-4d6d-803a-066f96eebdf6

import Definitions.hex_99.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_BlockRetr
import Definitions.hex_f4.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ToCellSurj
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Definitions.hex_70.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsUpUniMul
import Definitions.hex_36.hex_df.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_BlockCounting

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BlockCounting
open Formalism.MainNotions.S Matrix
variable {R : Type} [CommRing R] {n : ℕ} (a : Loc.Pt R n)
variable {a}
namespace Formalism.L2.SG.Pf.BlockCounting
theorem _root_.solution (i : Fin n) : ccU a (rv a i) = ccU a i := by unfold ccU; rw [bk_rv]
end Formalism.L2.SG.Pf.BlockCounting
