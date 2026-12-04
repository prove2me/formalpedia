-- Prove2me | solution 1 for P2M_Formalism_L2_SG_Pf_ptMat_apply__pv_ca7062b93acc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:12:13.562648+00:00
-- url     : https://prove2.me/submissions/e4f5bbe3-f6d1-41f1-b886-05e0e02c2f19

import Mathlib
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_3b.hex_6c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellBru
import Definitions.hex_eb.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValPf
import Theorems.hex_a9.hex_ce.Thm_Formalism_L2_SG_Pf_ptEntry_eq_pv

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
theorem _root_.solution (p : Point K N) (a b : Fin N) :
    ptMat p a b = if b.val = pσ p.1 a.val then pv p.1 a.val else 0 := by
  unfold ptMat
  exact ptEntry_eq_pv p.1 a b (by rw [p.2.2]; exact a.isLt)
end Formalism.L2.SG.Pf
