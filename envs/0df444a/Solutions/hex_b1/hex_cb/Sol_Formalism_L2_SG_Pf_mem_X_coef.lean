-- Prove2me | solution 1 for Formalism.L2.SG.Pf.mem_X_coef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:11:52.960766+00:00
-- url     : https://prove2.me/submissions/139f249f-81af-450b-9f3c-11ea3070d0c0

import Mathlib
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_3b.hex_6c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellBru
import Definitions.hex_eb.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValPf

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace Formalism.L2.SG.Pf
theorem _root_.solution {T : E} (F : FlagG S r T) {x : S.V} (hx : x ∈ F.X) :
    ∃ c : Fin r → E, x = ∑ i, c i • F.e i := by
  unfold FlagG.X at hx
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp hx
  exact ⟨c, hc.symm⟩
end Formalism.L2.SG.Pf
