-- Prove2me | solution 1 for Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts.isTr_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T05:09:40.028938+00:00
-- url     : https://prove2.me/submissions/d8f242fc-3d92-4c1e-8367-f3b50353073f

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Theorems.hex_d1.hex_41.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_sm_le
import Theorems.hex_e1.hex_97.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_phiIt_mem_pull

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
variable {L}
namespace Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts
theorem _root_.solution {c : ZMod n} (j M g sig : ℕ) {u : V} (hu : u ∈ sm X (L.N c)) :
    L.IsTr c j M g sig (L.γ c u - u) (B.lc ^ sig • L.phiIt c j u) := by
  refine ⟨Submodule.smul_mem _ _ (phiIt_mem_pull _ j (sm_le X _ hu)), 0, u, hu, ?_, ?_⟩ <;>
    simp only [pow_zero, one_smul, sub_self, zero_mem]
end Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts
