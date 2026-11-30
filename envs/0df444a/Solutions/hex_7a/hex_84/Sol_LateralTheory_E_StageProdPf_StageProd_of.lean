-- Prove2me | solution 1 for LateralTheory.E.StageProdPf.StageProd_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:05:39.533172+00:00
-- url     : https://prove2.me/submissions/56d8ed41-8af9-4ce1-b750-1eaa28a7e7e6

import Definitions.hex_42.hex_58.Def_Development_EtaleCohomology_EtaleSheaves_PartDiagCut
import Definitions.hex_3d.hex_48.Def_Development_EtaleCohomology_EtaleSheaves_StageProdPf
import Theorems.hex_66.hex_93.Thm_LateralTheory_E_StageProdPf_zero_not_mem_S

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.StageProdPf
open LateralTheory.E.PartDiagCut
namespace LateralTheory.E.StageProdPf
theorem _root_.solution (hloc : LateralTheory.E.HensCut.LocAIC) : LateralTheory.E.PartDiagCut.StageProd := by
  intro q B _ _ I hB hq P
  let R : Fin P.1.card → Type := fun k => Localization (S I (P.1.equivFin.symm k).1)
  refine ⟨P.1.card, R, fun k => inferInstance, fun k => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hloc B (S I (P.1.equivFin.symm k).1) (zero_not_mem_S I P _) hB
    refine ⟨h1, h2, ?_⟩
    have := hq.map (algebraMap B (R k))
    rwa [map_natCast] at this
  · exact ⟨(RingEquiv.piCongrLeft (fun e : P.1 => Localization (S I e.1)) P.1.equivFin.symm).symm⟩
end LateralTheory.E.StageProdPf
