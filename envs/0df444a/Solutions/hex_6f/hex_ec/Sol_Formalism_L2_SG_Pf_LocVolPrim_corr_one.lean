-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocVolPrim.corr_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:08:07.69443+00:00
-- url     : https://prove2.me/submissions/2015a1e9-fd26-4938-994e-b05356a8221e

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_3d.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocFramePrimJoint
import Definitions.hex_3b.hex_ae.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocVolPrim
import Theorems.hex_32.hex_ae.Thm_Formalism_L2_SG_Pf_LocVolPrim_int_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocVolPrim
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.Sub Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets
  Formalism.L2.SG.HidaSetting
open scoped nonZeroDivisors
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable (ι : K ≃+* L)
namespace Formalism.L2.SG.Pf.LocVolPrim
theorem _root_.solution : CorrFI ι 1 1 := fun y => by
  rw [FractionalIdeal.mem_one_iff, FractionalIdeal.mem_one_iff]
  exact (int_iff ι y).symm
end Formalism.L2.SG.Pf.LocVolPrim
