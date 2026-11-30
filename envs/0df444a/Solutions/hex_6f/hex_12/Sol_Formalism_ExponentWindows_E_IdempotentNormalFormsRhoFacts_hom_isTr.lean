-- Prove2me | solution 1 for Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts.hom_isTr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T05:24:50.530844+00:00
-- url     : https://prove2.me/submissions/79855479-0eee-4693-817a-221161fdaa53

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Theorems.hex_b5.hex_bf.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_hom_phiIt
import Theorems.hex_f0.hex_94.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_hom_pull
import Theorems.hex_6f.hex_15.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_hom_sm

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
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V V' : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] [AddCommGroup V'] [Module (PowerSeries O) V']
  {L : Lat B n V} {L' : Lat B n V'} (h : LatHom L L')
namespace Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts
theorem _root_.solution {c : ZMod n} {j M g sig : ℕ} {z τ : V} (ht : L.IsTr c j M g sig z τ) :
    L'.IsTr c j M g sig (h.f z) (h.f τ) := by
  obtain ⟨hτ, K, v, hv, hz, hf⟩ := ht
  refine ⟨hom_pull h hτ, K, h.f v, hom_sm h (fun u hu => h.map_N c u hu) hv, ?_, ?_⟩
  · have := hom_sm h (fun u hu => h.map_N c u hu) hz
    simpa only [map_sub, map_smul, h.γ_comm] using this
  · have := hom_sm h (fun u hu => hom_pull h hu) hf
    simpa only [map_sub, map_smul, hom_phiIt] using this
end Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts
