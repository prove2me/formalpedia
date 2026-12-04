-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocUnramB.Mono.int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:39:50.64259+00:00
-- url     : https://prove2.me/submissions/88a64274-534a-45d9-9ded-bcea495593aa

import Mathlib
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Definitions.hex_83.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumBCut
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Definitions.hex_0b.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocUnramB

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
theorem _root_.solution : ∀ a b, W a b ∈ R := fun a b => by
  rw [H.hW]; split_ifs
  · exact H.hc a
  · exact R.zero_mem
end Formalism.L2.SG.Pf.LocUnramB.Mono
