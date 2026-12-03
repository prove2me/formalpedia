-- Prove2me | solution 1 for GlobalTheory.IntClLocal.isLocalRing_integralClosure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T23:32:40.516388+00:00
-- url     : https://prove2.me/submissions/e079b203-a85e-4c5f-b3c7-cb5d257f7221

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_4c.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsSepClosedResidueFieldPowerSeriesComplex
import Definitions.hex_9e.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GaloisOfPrimePowerDegree
import Definitions.hex_88.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsLocalRingOfIsIntegralOfHenselian
import Theorems.hex_c0.hex_a4.Thm_GlobalTheory_IntClLocal_isLocalRing_of_isIntegral_of_henselian

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing GlobalTheory.EtC TensorProduct
open GlobalTheory GlobalTheory.IntClLocal
namespace GlobalTheory.IntClLocal
theorem _root_.solution : ∀ (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K], SH O → ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Algebra O Ω] [IsScalarTower O K Ω], IsLocalRing (integralClosure O Ω) := by
  intro O K _ _ _ _ _ _ hSH Ω _ _ _ _ _
  obtain ⟨hH, -⟩ := hSH
  exact isLocalRing_of_isIntegral_of_henselian O (integralClosure O Ω)
end GlobalTheory.IntClLocal
