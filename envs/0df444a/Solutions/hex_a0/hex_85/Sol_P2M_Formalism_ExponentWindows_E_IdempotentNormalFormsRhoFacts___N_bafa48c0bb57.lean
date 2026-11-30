-- Prove2me | solution 1 for P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts___N_bafa48c0bb57
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:10:25.923775+00:00
-- url     : https://prove2.me/submissions/45e0155c-c913-46ac-aab3-f771a6a9a711

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Theorems.hex_d1.hex_41.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_sm_le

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
theorem _root_.solution (h1 : ∀ i, ∀ v ∈ L.N i, L.γ i v - v ∈ sm X (L.N i)) {i : ZMod n} {v : V}
    (hv : v ∈ L.N i) : L.γ i v ∈ L.N i := by
  have h := (L.N i).add_mem (sm_le X (L.N i) (h1 i v hv)) hv
  rwa [sub_add_cancel] at h
end Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts
