-- Prove2me | solution 1 for Formalism.L2.SG.TermOp.IdBlocks.idCellOffC_of_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T12:14:53.918914+00:00
-- url     : https://prove2.me/submissions/3d11a5e5-ee22-4426-ab8d-a88cad7f188d

import Definitions.hex_6e.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_KExpCut
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_f4.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHNeat
import Definitions.hex_f1.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdBlocks
import Theorems.hex_2a.hex_c3.Thm_Formalism_L2_SG_TermOp_IdBlocks_idOffBlocks_of
import Theorems.hex_93.hex_4b.Thm_Formalism_L2_SG_Closed_level_subgroup_properties
import Theorems.hex_0d.hex_86.Thm_Formalism_L2_SG_TermOp_KExpCut_idCellOffC_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate ENNReal InnerProductSpace
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.IdBlocks
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp.KExpCut Formalism.L2.SG.Full
namespace Formalism.L2.SG.TermOp.IdBlocks
theorem _root_.solution (hV : VolPosC) (hS : IdOffC) : IdCellOffC :=
  idCellOffC_of fun D X Y u u' hFE hOI => by
    obtain ⟨_, hH⟩ := hV D X Y u (Formalism.L2.SG.Closed.level_subgroup_properties X)
    obtain ⟨hC, hI, hR⟩ := hS D X Y u u' hFE
    exact idOffBlocks_of (Y.cs u) (Y.cs u') (Y.FN u) (Y.FN u') hFE hOI
      (ENNReal.toReal_pos_iff.1 hH).2.ne hC hI hR
end Formalism.L2.SG.TermOp.IdBlocks
