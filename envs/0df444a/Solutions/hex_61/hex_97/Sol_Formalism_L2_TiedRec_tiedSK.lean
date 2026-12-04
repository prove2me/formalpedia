-- Prove2me | solution 1 for Formalism.L2.TiedRec.tiedSK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:07:40.715663+00:00
-- url     : https://prove2.me/submissions/ceec62a0-ee0e-48a4-a602-f4c6bbbe911e

import Definitions.hex_a2.hex_86.Def_Formalism_LocalToGlobal_ClassS
import Definitions.hex_61.hex_14.Def_Formalism_LocalToGlobal_ClassSK
import Definitions.hex_57.hex_9e.Def_Formalism_LocalToGlobal_ClassSLinks
import Definitions.hex_6e.hex_cf.Def_Formalism_LocalToGlobal_ClassSR
import Definitions.hex_1a.hex_16.Def_Formalism_LocalToGlobal_HilbertRowConditions_RowPinMin
import Definitions.hex_23.hex_27.Def_Formalism_LocalToGlobal_RatioJoints_CharacterProductEqOne
import Definitions.hex_32.hex_8d.Def_Formalism_LocalToGlobal_UnitaryNorms_DatumS
import Definitions.hex_5d.hex_33.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeilEq
import Definitions.hex_b9.hex_ef.Def_Formalism_LocalToGlobal_ClassRec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
open Formalism Formalism.L2
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {K : MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC}
namespace Formalism.L2
namespace TiedRec
theorem _root_.solution {ex : Extra D L hT Gi Gl K Y cX} (h : TiedRec ex) : LinkedFamilyKernelCondition ex :=
  let ⟨R⟩ := h; ⟨R.T⟩
end TiedRec
end Formalism.L2
