-- Prove2me | solution 1 for Formalism.L2.SG.Pf.pt_eq_of_struct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:24:46.503162+00:00
-- url     : https://prove2.me/submissions/66d86075-9021-4177-bd8b-8816e161caea

import Mathlib
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_3b.hex_6c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellBru
import Definitions.hex_eb.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValPf
import Theorems.hex_e2.hex_ae.Thm_Formalism_L2_SG_Pf_pts_inj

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
variable {K : Type} [Field K] {N : ℕ}
namespace Formalism.L2.SG.Pf
theorem _root_.solution (p p' : Point K N) (h : ∀ i, i < N → pσ p.1 i = pσ p'.1 i ∧ pv p.1 i = pv p'.1 i) :
    p = p' :=
  Subtype.ext (pts_inj p.1 p'.1 p.2.1 p'.2.1 (by rw [p.2.2, p'.2.2]) (fun i hi => h i (by rw [← p.2.2]; exact hi)))
end Formalism.L2.SG.Pf
