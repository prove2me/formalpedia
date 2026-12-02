-- Prove2me | solution 1 for GroundTheory.ProfCoh.finrank_dual_invariants
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T15:54:38.36874+00:00
-- url     : https://prove2.me/submissions/3dc62a9c-1b46-476c-990b-b53b1929cde7

import Mathlib
import Definitions.hex_41.hex_fa.Def_GroundTheory_GlobalFields_HerbrandQuotients_SUnitsPerm
import Definitions.hex_ee.hex_f8.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_CoprimeTwist
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_ae.hex_02.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_OrbitInvariants
import Theorems.hex_13.hex_03.Thm_GroundTheory_ProfCoh_range_averageMap
import Theorems.hex_1a.hex_ac.Thm_GroundTheory_ProfCoh_averageMap_dual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open Representation MulAction
open scoped TensorProduct
universe u
noncomputable section
variable {k G V : Type*} [Field k] [Group G] [Fintype G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V)
namespace GroundTheory.ProfCoh
theorem _root_.solution [FiniteDimensional k V] (hG : (Fintype.card G : k) ≠ 0) :
    Module.finrank k ρ.dual.invariants = Module.finrank k ρ.invariants := by
  let _ := invertibleOfNonzero hG
  rw [← range_averageMap, ← range_averageMap, averageMap_dual]
  exact LinearMap.finrank_range_dualMap_eq_finrank_range _
end GroundTheory.ProfCoh
