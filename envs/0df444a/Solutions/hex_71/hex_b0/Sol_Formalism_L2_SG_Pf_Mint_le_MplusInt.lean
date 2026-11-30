-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Mint_le_MplusInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:47:16.415129+00:00
-- url     : https://prove2.me/submissions/b52d939f-5012-45d1-8d94-b1c5bb54192c

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Theorems.hex_83.hex_43.Thm_Formalism_L2_SG_Pf_UU_eq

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
variable {g : ℕ} {Λ : Submodule (𝓞 E) S.V} {F : LFlag S r T} {F' : LFlag S r T'}
namespace Formalism.L2.SG.Pf
theorem _root_.solution : Mint Λ g F F' ≤ MplusInt Λ g F F' := by
  rw [Mint, Submodule.span_le]
  rintro v (hv | ⟨w, ⟨hwU, hwg⟩, rfl⟩)
  · exact Submodule.mem_sup_left (by rw [UU_eq]; exact Submodule.mem_sup_left hv)
  · have hwU' : w ∈ Apart Λ F ⊔ Apart Λ F' := by rw [← UU_eq]; exact hwU
    obtain ⟨u, hu, u', hu', rfl⟩ := Submodule.mem_sup.1 hwU'
    have e1 : u' - -u = u + u' := by rw [sub_neg_eq_add, add_comm]
    refine Submodule.mem_sup_right (Submodule.subset_span ⟨u', hu', -u, Submodule.neg_mem _ hu, ?_, ?_⟩)
    · rw [e1]; exact hwg
    · show (g : E)⁻¹ • (u + u') = (g : E)⁻¹ • (u' - -u)
      rw [e1]
end Formalism.L2.SG.Pf
