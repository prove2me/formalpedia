-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__isIntegral_halfA__56bdfe5943d4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T07:05:19.133471+00:00
-- url     : https://prove2.me/submissions/dda536f2-5908-469d-9948-34039e2efb55

import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_84.hex_11.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Primes
import Definitions.hex_28.hex_e3.Def_Formalism_LocalRingCardinality_DataSpaces
import Definitions.hex_08.hex_41.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleRanksRankComplement
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_93.hex_66.Def_Formalism_TameInertiaTowers_TowerFieldFoundations
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Theorems.hex_5d.hex_bb.Thm_P2M_Formalism_BasicNotions_Examples__aE_sq_0db5eacfb8e6
import Theorems.hex_6f.hex_48.Thm_P2M_Formalism_BasicNotions_Examples__isIntegral_half_21de1c7ae89b
import Theorems.hex_d2.hex_ae.Thm_P2M_Formalism_BasicNotions_Examples__q_mod_four_7b9642381ec2
import Theorems.hex_af.hex_a2.Thm_Formalism_FrobeniusOrbits_ConjReal_aE_sq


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
open Polynomial
variable {R : Ranks} (H : Host R)
namespace Formalism.BasicNotions.Examples₂
theorem _root_.solution : IsIntegral ℤ ((1 - H.sqq) / 2) := by
  obtain ⟨k, hk⟩ := q_mod_four H
  have h := isIntegral_half (-H.sqq) k (by rw [neg_sq, aE_sq H, hk]; push_cast; ring)
  rwa [← sub_eq_add_neg] at h
end Formalism.BasicNotions.Examples₂
