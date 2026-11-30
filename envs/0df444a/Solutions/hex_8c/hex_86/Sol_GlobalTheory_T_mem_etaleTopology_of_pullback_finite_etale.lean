-- Prove2me | solution 1 for GlobalTheory.T.mem_etaleTopology_of_pullback_finite_etale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:29:55.124254+00:00
-- url     : https://prove2.me/submissions/96022dbb-d223-4d00-945c-a3a9c2cdb4b6

import Mathlib
import Definitions.hex_9d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemEtaleTopologyOfPullbackFiniteEtale
import Mathlib
import Definitions.hex_c6.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FibrePointsLEId
import Definitions.hex_69.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemEtaleTopologyOfPullbackFiniteEtaleStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {Z X : Scheme.{0}} (f : Z ⟶ X) [IsFinite f] [Etale f] (T : Sieve X), T.pullback f ∈ Scheme.etaleTopology Z → (∀ {V : Scheme.{0}} (v : V ⟶ X), IsEmpty (pullback f v : Scheme.{0}) → T v) → T ∈ Scheme.etaleTopology X := by
  first | (exact @GlobalTheory.EtC.Tr.mem_etaleTopology_of_pullback_finite) | (exact GlobalTheory.EtC.Tr.mem_etaleTopology_of_pullback_finite) | (intros; apply GlobalTheory.EtC.Tr.mem_etaleTopology_of_pullback_finite  <;> assumption)
end _root_.GlobalTheory.T
