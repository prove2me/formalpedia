-- Prove2me | solution 1 for Formalism.ExponentWindows.E.PhiGammaCoboundaries.cob_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T21:22:18.986034+00:00
-- url     : https://prove2.me/submissions/fcbf7f2c-0bdf-462f-bb82-02e72ac391bc

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_01.hex_a8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_BaseGamC
import Theorems.hex_7f.hex_05.Thm_Formalism_ExponentWindows_E_PhiGammaCoboundaries_base_phi_C
import Theorems.hex_54.hex_bb.Thm_Formalism_ExponentWindows_E_PhiGammaCoboundaries_base_gam_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open Formalism.ExponentWindows.E.PhiGammaCoboundaries
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V]
namespace Formalism.ExponentWindows.E.PhiGammaCoboundaries
theorem _root_.solution (L : Lat B n V) (a : O) {y z : ZMod n → V} (h : L.IsCobound y z) :
    L.IsCobound (C a • y) (C a • z) := by
  obtain ⟨m, rfl, rfl⟩ := h
  refine ⟨C a • m, ?_, ?_⟩ <;> funext i <;>
    simp only [Lat.dφ, Lat.dγ, Pi.smul_apply, L.φ_semi, L.γ_semi, base_phi_C, base_gam_C, smul_sub]
end Formalism.ExponentWindows.E.PhiGammaCoboundaries
