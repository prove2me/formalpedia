-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__T_norm0_497428c325d5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T07:40:48.596152+00:00
-- url     : https://prove2.me/submissions/6a1d64d6-2251-4301-b5e1-692581723632

import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_84.hex_11.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Primes
import Definitions.hex_28.hex_e3.Def_Formalism_LocalRingCardinality_DataSpaces
import Definitions.hex_08.hex_41.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleRanksRankComplement
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_93.hex_66.Def_Formalism_TameInertiaTowers_TowerFieldFoundations
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Theorems.hex_d4.hex_f0.Thm_P2M_Formalism_BasicNotions_Examples___0_mem_K_e38fe37fc731
import Theorems.hex_49.hex_08.Thm_P2M_Formalism_BasicNotions_Examples___0_norm_d343fc88a443
import Theorems.hex_ef.hex_74.Thm_P2M_Formalism_BasicNotions_Examples___0_cong_b4206119e400
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition
open scoped Pointwise
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
namespace Formalism.BasicNotions.Examples₂
theorem _root_.solution : ∃ π : 𝓞 H0.E, (π : H0.E) ∈ H0.K ∧
    (π : H0.E) * H0.conj (π : H0.E) = (T0 : H0.E) ∧
    (π - 1) ∈ Ideal.span {((H0.QS * H0.q * H0.d * (H0.g 0 * H0.g 1) ^ 2 : ℕ) : 𝓞 H0.E)} :=
  ⟨π0O, π0_mem_K, π0_norm, π0_cong⟩
end Formalism.BasicNotions.Examples₂
