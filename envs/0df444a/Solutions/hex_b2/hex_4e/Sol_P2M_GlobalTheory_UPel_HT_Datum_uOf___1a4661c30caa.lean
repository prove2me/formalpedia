-- Prove2me | solution 1 for P2M_GlobalTheory_UPel_HT_Datum_uOf___1a4661c30caa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T22:39:14.533527+00:00
-- url     : https://prove2.me/submissions/91e08d71-f45a-403e-89be-b20ad704a8e9

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_84.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIntMulIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Polynomial
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime] (D : Datum p)
namespace GlobalTheory.UPel.HT
namespace Datum
theorem _root_.solution (r : ℚ_[p]) (hr : r ^ 2 - D.tr * r + D.nm = 0) :
    D.uOf r hr ⟨D.ω, IntermediateField.mem_adjoin_simple_self ℚ _⟩ = r := by
  rw [Datum.uOf, RingHom.comp_apply]
  exact PowerBasis.lift_gen _ _ _
end Datum
end GlobalTheory.UPel.HT
