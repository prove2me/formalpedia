-- Prove2me | solution 1 for GlobalTheory.HL.GCoordEx.sum_sg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:16:38.344646+00:00
-- url     : https://prove2.me/submissions/637c5948-8e68-4cd4-8715-d81b13596a5f

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_3c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NotField
import Definitions.hex_b1.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_ExistsDualGen
import Definitions.hex_b3.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanDifferentEqLocalGenerator
import Definitions.hex_08.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGlobalCoordinatesRationalFlagPair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.HL GlobalTheory.LocOver
open scoped Pointwise ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.GCoordEx
open ValuativeRel
variable {D : D7}
namespace GlobalTheory.HL.GCoordEx
theorem _root_.solution {R : Type} [AddCommMonoid R] (g : Fin (nV D) → Fin (nV D) → R) :
    ∑ i, ∑ j, g (sg D i) (sg D j) = ∑ i, ∑ j, g i j := by
  calc ∑ i, ∑ j, g (sg D i) (sg D j) = ∑ i, ∑ j, g (sg D i) j :=
        Finset.sum_congr rfl fun i _ => Equiv.sum_comp (sg D) (g (sg D i))
    _ = ∑ i, ∑ j, g i j := Equiv.sum_comp (sg D) (fun i => ∑ j, g i j)
end GlobalTheory.HL.GCoordEx
