-- Prove2me | solution 1 for Formalism.L2.SG.Pf.X_le_orth_sat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:19:13.430415+00:00
-- url     : https://prove2.me/submissions/0955428e-bb9c-4156-8f37-acfbeca63086

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Theorems.hex_35.hex_9c.Thm_Formalism_L2_SG_Pf_hT_span_right
import Theorems.hex_86.hex_15.Thm_P2M_Formalism_L2_SG_Pf_mem_orth__87c6f3b26d72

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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Saturated
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : E}
namespace Formalism.L2.SG.Pf
theorem _root_.solution (F : LFlag S r T) : Xsp F ≤ orth S (Xsp F) := by
  intro v hv
  rw [mem_orth']
  refine hT_span_left ?_
  rintro _ ⟨a, rfl⟩
  exact hT_span_right (fun x hx => by obtain ⟨b, rfl⟩ := hx; exact F.fl.e_iso a b) v hv
end Formalism.L2.SG.Pf
