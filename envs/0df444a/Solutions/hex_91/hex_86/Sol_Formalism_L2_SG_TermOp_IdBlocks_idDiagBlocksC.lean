-- Prove2me | solution 1 for Formalism.L2.SG.TermOp.IdBlocks.idDiagBlocksC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:51:17.814164+00:00
-- url     : https://prove2.me/submissions/60824fac-c5fc-40f7-9892-fa9040c29f1c

import Definitions.hex_6e.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_KExpCut
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_f4.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHNeat
import Definitions.hex_f1.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdBlocks
import Theorems.hex_a3.hex_ee.Thm_Formalism_L2_SG_TermOp_IdBlocks_idDiagBlocks_of
import Theorems.hex_93.hex_4b.Thm_Formalism_L2_SG_Closed_level_subgroup_properties
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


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
  Formalism.L2.SG.PoincareInHH.Cut
namespace Formalism.L2.SG.TermOp.IdBlocks
theorem _root_.solution (hV : VolPosC) (hI : PiIrrC) (hM : IdMeetC) (D : D7) (X : HidaSetting D) (Y : Full X)
    (u : D.what₂.Word) (hC : NeatKu X u Y.hK)
    (hFE : FundExists X u u (X.Fu u) (X.Fu u) (Y.what₂ u) (Y.what₂ u)) :
    IdDiagBlocks (X.Fu u) (Y.cs u) (Y.FN u) := by
  have hK2 := Formalism.L2.SG.Closed.level_subgroup_properties X
  obtain ⟨hN, hH⟩ := hV D X Y u hK2
  obtain ⟨h1, h2, h3, h4⟩ := hM D X Y u hC hFE
  exact idDiagBlocks_of (Y.cs u) (Y.FN u) hK2 hFE (hI D X u) hH
    (pos_of_mul_pos_right hN ENNReal.toReal_nonneg) h1 h2 h3 h4
end Formalism.L2.SG.TermOp.IdBlocks
