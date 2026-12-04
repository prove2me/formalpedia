-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabIntSh.stabIntShape_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:31:59.742632+00:00
-- url     : https://prove2.me/submissions/21f8a9fa-5b24-4e60-87e9-67c961ef06cf

import Mathlib
import Definitions.hex_17.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEnds
import Definitions.hex_69.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StabLoc
import Definitions.hex_9d.hex_a8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_AtNormRep
import Definitions.hex_76.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfGrp
import Definitions.hex_83.hex_6b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfSk
import Theorems.hex_71.hex_99.Thm_Formalism_L2_SG_Pf_StabIntSh_loc_iff
import Theorems.hex_e5.hex_0c.Thm_Formalism_L2_SG_Pf_StabIntSh_glob_iff
import Theorems.hex_82.hex_0f.Thm_Formalism_L2_SG_Pf_StabIntGrp_mem_stabInt_iff
import Theorems.hex_2b.hex_b4.Thm_Formalism_L2_SG_Pf_StabShape_mem_stabIntSet_iff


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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal Formalism.MainNotions.S.LocalSplitGroups
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabIntSh
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}
namespace Formalism.L2.SG.Pf.StabIntSh
theorem _root_.solution (hL : LocShapeL D) (hG : LocShapeG D) (hLG : LocGlob D) (hNZ : ShapeNZ D) :
    StabIntShapeC D := by
  intro δ M hA u u' w a
  rw [StabIntGrp.mem_stabInt_iff, StabShape.mem_stabIntSet_iff δ M u u' hA w a]
  constructor
  · rintro ⟨ha, b, hb, hW, hp⟩
    exact ⟨ha, b, hb, hW, (glob_iff hLG hNZ a b).1 fun p => (loc_iff hL hG (p := p) hA ha hb).1 (hp p)⟩
  · rintro ⟨ha, b, hb, hW, he⟩
    exact ⟨ha, b, hb, hW, fun p => (loc_iff hL hG (p := p) hA ha hb).2 ((glob_iff hLG hNZ a b).2 he p)⟩
end Formalism.L2.SG.Pf.StabIntSh
