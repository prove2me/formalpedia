-- Prove2me | solution 2 for Formalism.L2.SG.Pf.LocUnramB.Mono.isGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:10:09.013081+00:00
-- url     : https://prove2.me/submissions/23f73b4f-3709-41de-ae8f-a6d64f38d6d3

import Mathlib
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Definitions.hex_83.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumBCut
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Definitions.hex_0b.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocUnramB
import Theorems.hex_e6.hex_90.Thm_Formalism_L2_SG_Pf_LocUnramB_Mono_mul_inv
import Theorems.hex_90.hex_d2.Thm_Formalism_L2_SG_Pf_LocUnramB_Mono_int
import Theorems.hex_f0.hex_1b.Thm_Formalism_L2_SG_Pf_LocUnramB_Mono_inv_int
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_9c.hex_a4.Thm_UpperTheory_MUQ_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocUnramB
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups MeasureTheory Formalism.L2.SG.Pf.AtPt
open Classical
variable {E : Type} [CommRing E] (R : Subring E) {m : ℕ}
open Formalism.L2.SG.Pf.LocUnramB.Mono
variable {R} {W : Matrix (Fin m) (Fin m) E} (H : Mono R W)
include H
namespace Formalism.L2.SG.Pf.LocUnramB.Mono
theorem _root_.solution : IsGL R W := ⟨H.int, H.inv, H.inv_int, H.mul_inv⟩
end Formalism.L2.SG.Pf.LocUnramB.Mono
