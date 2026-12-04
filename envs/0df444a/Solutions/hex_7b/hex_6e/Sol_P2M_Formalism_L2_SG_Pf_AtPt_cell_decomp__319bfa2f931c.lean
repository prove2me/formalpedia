-- Prove2me | solution 1 for P2M_Formalism_L2_SG_Pf_AtPt_cell_decomp__319bfa2f931c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:00:37.977435+00:00
-- url     : https://prove2.me/submissions/31b7e908-101f-4347-b2c7-004e62a79c6d

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Theorems.hex_e8.hex_db.Thm_Formalism_L2_SG_Pf_AtPt_zhatOM_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AtPt
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.SG.Pf.AtPt
theorem _root_.solution {T T' : D.host.E} (F : LFlag (VS D) D.R.rS T) (F' : LFlag (VS D) D.R.rS T')
    (w : Point D.host.E (D.R.rS + 1)) (hcell : IsInCell (ZhatOM (ZhatL F F')) w) :
    ∃ L U : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) D.host.E, IsLo L ∧ IsUp U ∧
      ZhatL F F' * Sg D.host.E D.R.rS = L * ptMat w * U := by
  obtain ⟨L, U, hL, hU, h⟩ := hcell
  refine ⟨L, U, ⟨fun a => (hL a a).2 rfl, fun a b hab => (hL a b).1 hab⟩,
    ⟨fun a => (hU a a).2 rfl, fun a b hab => (hU b a).1 hab⟩, ?_⟩
  rw [← zhatOM_eq]; exact h
end Formalism.L2.SG.Pf.AtPt
