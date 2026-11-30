-- Prove2me | solution 1 for Formalism.MainNotions.S.TieN.JtOrbOKN.ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T06:23:53.633381+00:00
-- url     : https://prove2.me/submissions/12f78ea3-9b34-4665-967b-b5c198e8c6a1

import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_e9.hex_45.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalGroupInFamilyNontrivial
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_60.hex_07.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CntPartners
import Definitions.hex_25.hex_59.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrameFixingOrbitRelation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.TieN
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open MeasureTheory Matrix Formalism.QuantumDeterminants
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {Cw : ℝ}
namespace Formalism.MainNotions.S.TieN
namespace JtOrbOKN
theorem _root_.solution {Y : LoopTie D large₂ X u u' Cw} (h : JtOrbOKN Y) : JtOrbOK Y := by
  obtain ⟨Rf, -, hR⟩ := h
  exact ⟨Rf, hR⟩
end JtOrbOKN
end Formalism.MainNotions.S.TieN
