-- Prove2me | solution 1 for Formalism.L2.SG.Pf.isGeneric_iff_MplusInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:31:42.212008+00:00
-- url     : https://prove2.me/submissions/032266fb-d97d-45b8-b71c-60801aab19a3

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Theorems.hex_a3.hex_99.Thm_Formalism_L2_SG_Pf_Mplus_eq_MplusInt
import Theorems.hex_b2.hex_92.Thm_Formalism_L2_SG_Pf_MplusInt_away
import Theorems.hex_9b.hex_4b.Thm_Formalism_L2_SG_Pf_eq_of_locP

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
theorem _root_.solution (hL : IsLift Λ F) (hF : IsFixedConv Λ g F) (hL' : IsLift Λ F')
    (hF' : IsFixedConv Λ g F') (hadm : IsAdmissible Λ g F F') :
    IsGeneric Λ g F F' ↔ BLat Λ F F' = MplusInt Λ g F F' := by
  constructor
  · rintro ⟨ξ, hξ, h⟩
    apply eq_of_locP
    intro P
    by_cases hg : (g : 𝓞 E) ∈ P.asIdeal
    · rw [(h P).1 hg, Mplus_eq_MplusInt hL hF hL' hF' P hg ξ hξ]
    · rw [(h P).2 hg, MplusInt_away P hg]
  · intro h
    obtain ⟨ξ, hξ⟩ := hadm
    refine ⟨ξ, hξ, fun P => ⟨fun hg => ?_, fun hg => ?_⟩⟩
    · rw [h, Mplus_eq_MplusInt hL hF hL' hF' P hg ξ hξ]
    · rw [h, MplusInt_away P hg]
end Formalism.L2.SG.Pf
