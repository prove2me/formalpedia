-- Prove2me | solution 1 for GlobalTheory.PolFan.mem_balForms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T09:48:43.244572+00:00
-- url     : https://prove2.me/submissions/adc36d6d-b34b-42cd-acee-2c83601f8b67

import Mathlib
import Definitions.hex_97.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIvDOfDefinite
import Definitions.hex_dd.hex_46.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EqZeroOfApplySelf
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SumMulEqZeroOfSumToReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM
open GlobalTheory GlobalTheory.PolFan
variable {O : Type} [CommRing O] (bar : O → O) (X : Type) [AddCommGroup X] [Module O X]
  {X₁ : Type} [AddCommGroup X₁] [Module O X₁]
variable {bar X}
namespace GlobalTheory.PolFan
theorem _root_.solution {β : LinearMap.BilinForm ℤ X} : β ∈ balForms bar X ↔
    (∀ y z, β y z = β z y) ∧ ∀ (a : O) y z, β (a • y) z = β y (bar a • z) := Iff.rfl
end GlobalTheory.PolFan
