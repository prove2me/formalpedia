-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.FinExtTop.algebraMap_mem_fracB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T23:39:11.399083+00:00
-- url     : https://prove2.me/submissions/16472ac0-8ea2-4c3f-a97e-b4e9e0952b99

import Definitions.hex_3b.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteExtensionTopology_Imports
import Definitions.hex_12.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteExtensionTopology_AddPreservesExpCongruence
import Theorems.hex_7f.hex_37.Thm_PI_UnitaryGroupMassFormula_FinExtTop_mem_fracB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.FinExtTop
open PI.FinExtTop Topology Filter
variable {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
namespace PI.UnitaryGroupMassFormula.FinExtTop
theorem _root_.solution {ϖ : O'} {i : ℕ} {x : O'} :
    algebraMap O' (FractionRing O') x ∈ fracB ϖ i ↔ ϖ ^ i ∣ x := by
  rw [mem_fracB]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, by rw [mul_comm]; exact IsFractionRing.injective O' (FractionRing O') hc⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, by rw [mul_comm]⟩
end PI.UnitaryGroupMassFormula.FinExtTop
