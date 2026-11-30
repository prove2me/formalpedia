-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Apart_le_Xplus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:39:42.729775+00:00
-- url     : https://prove2.me/submissions/aca5dfa4-5ba8-4523-8de6-6712a8afa124

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Theorems.hex_5d.hex_c8.Thm_Formalism_L2_SG_Pf_smul_O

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace Formalism.L2.SG.Pf
theorem _root_.solution {Λ : Submodule (𝓞 E) S.V} {F : LFlag S r T} (hL : IsLift Λ F) (v : S.V)
    (hv : v ∈ Apart Λ F) : v ∈ Xsp F ⊔ Submodule.span E {F.fl.z} := by
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hv
  refine Submodule.add_mem_sup hx.2 ?_
  obtain ⟨o, rfl⟩ := Submodule.mem_span_singleton.1 hy
  rw [hL.2, smul_O]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
end Formalism.L2.SG.Pf
