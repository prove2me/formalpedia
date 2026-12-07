-- Prove2me | solution 2 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA.isoG_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:42:08.356481+00:00
-- url     : https://prove2.me/submissions/6b2cfe56-4893-48e5-a152-465ae66d0c60

import Mathlib
import Definitions.hex_ee.hex_39.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarMinors
import Definitions.hex_b7.hex_0b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarIsomG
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
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA
open Formalism.MainNotions.S
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E}
theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (u u' : ι → S.V) (v : S.V) :
    isoG u u' v = v - lin u (pc u v) + lin u' (pc u v) := by 
  rfl
