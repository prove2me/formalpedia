-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RelativeIndexFlags.xsp_le_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T05:51:19.375102+00:00
-- url     : https://prove2.me/submissions/567890ce-8499-4cd0-b346-25fa96fc7dd1

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_dd.hex_87.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_HTSpanLeft
import Theorems.hex_09.hex_60.Thm_Formalism_L2_SG_Pf_RelativeIndexFlags_mem_orth_iff
import Theorems.hex_f3.hex_9a.Thm_Formalism_L2_SG_Pf_RelativeIndexFlags_hT_span_left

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RelativeIndexFlags
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E}
variable (Λ : Submodule (𝓞 E) S.V)
variable {Λ}
variable {r : ℕ}
namespace Formalism.L2.SG.Pf.RelativeIndexFlags
theorem _root_.solution {T : E} (F : LFlag S r T) : Xsp F ≤ orth S (Xsp F) := by
  intro y hy
  rw [mem_orth_iff]
  intro x hx
  refine hT_span_left F.fl.e y (fun a => ?_) x hx

  have hk : Xsp F ≤ LinearMap.ker (S.hT (F.fl.e a)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨b, rfl⟩
    exact F.fl.e_iso a b
  exact hk hy
end Formalism.L2.SG.Pf.RelativeIndexFlags
