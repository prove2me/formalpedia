-- Prove2me | solution 1 for GlobalTheory.GraphTr.span_bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:45:08.706471+00:00
-- url     : https://prove2.me/submissions/db3ab181-f66a-4154-9d0d-c7388bf2de8d

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_54.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalIsometryExtendsLocalIsometry
import Definitions.hex_49.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalThetaGraphRationalIsometryMovedLattice
import Theorems.hex_03.hex_93.Thm_GlobalTheory_LocExt_baseChange_mem_span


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
open GlobalTheory GlobalTheory.GraphTr
variable {D : D7}
namespace GlobalTheory.GraphTr
theorem _root_.solution (p : PlF D) (s : Set (VS D).V) :
    Submodule.span (D.s.atP p).Ep (baseChange₂ D p '' (Submodule.span D.host.E s : Set (VS D).V)) =
      Submodule.span (D.s.atP p).Ep (baseChange₂ D p '' s) := by
  apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨x, hx, rfl⟩; exact GlobalTheory.LocExt.baseChange_mem_span p hx
  · exact Submodule.span_mono (Set.image_mono Submodule.subset_span)
end GlobalTheory.GraphTr
