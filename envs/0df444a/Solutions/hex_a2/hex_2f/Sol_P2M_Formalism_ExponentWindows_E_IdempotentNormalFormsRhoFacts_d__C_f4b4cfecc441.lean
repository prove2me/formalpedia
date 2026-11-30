-- Prove2me | solution 1 for P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_d__C_f4b4cfecc441
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:08:52.252003+00:00
-- url     : https://prove2.me/submissions/35279dd8-04c8-4883-ac5d-69d0bf5b5daa

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Theorems.hex_6e.hex_f6.Thm_P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts___C_ec54db3e6389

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
open Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)
namespace Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts
theorem _root_.solution (m : O) (a : ZMod n → V) : L.dγ (C m • a) = C m • L.dγ a := by
  funext i
  simp only [Lat.dγ, Pi.smul_apply, γ_C, smul_sub]
end Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts
