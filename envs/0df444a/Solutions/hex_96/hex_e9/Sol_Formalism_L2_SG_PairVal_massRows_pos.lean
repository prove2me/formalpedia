-- Prove2me | solution 1 for Formalism.L2.SG.PairVal.massRows_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:09:37.893817+00:00
-- url     : https://prove2.me/submissions/d494dfbe-2520-44d2-a09d-cf7ae36af7ce

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_59.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_CntLocal
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_60.hex_07.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CntPartners
import Definitions.hex_15.hex_24.Def_Formalism_HermitianCurvature_StatementPB
import Definitions.hex_91.hex_03.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TermTiesEmptyOfLargeIndex
import Definitions.hex_25.hex_59.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrameFixingOrbitRelation
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Theorems.hex_8b.hex_36.Thm_Formalism_L2_SG_PairVal_wRow_pos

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PairVal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
  (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V))
namespace Formalism.L2.SG.PairVal
theorem _root_.solution (hA : AutFin D F0 what₂) (hne : what₂.Nonempty) : 0 < Cnt.massRows D F0 what₂ := by
  unfold Cnt.massRows
  exact Finset.sum_pos (fun Λ hΛ => wRow_pos D F0 (hA Λ hΛ)) hne
end Formalism.L2.SG.PairVal
