-- Prove2me | solution 1 for GroundTheory.ProfCoh.finrank_invariants_stabilizer_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T15:50:24.431533+00:00
-- url     : https://prove2.me/submissions/67279c08-49ba-4f0f-b9df-52979e7e112c

import Mathlib
import Definitions.hex_41.hex_fa.Def_GroundTheory_GlobalFields_HerbrandQuotients_SUnitsPerm
import Definitions.hex_ee.hex_f8.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_CoprimeTwist
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_ae.hex_02.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_OrbitInvariants
import Theorems.hex_ab.hex_c7.Thm_GroundTheory_ProfCoh_finrank_invariants_map_conj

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
variable {k G H V W : Type*} [CommRing k] [Group G] [Group H] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] (ρ : Representation k G V)
namespace GroundTheory.ProfCoh
theorem _root_.solution {X : Type*} [MulAction G X] (g : G) (x : X) :
    Module.finrank k (Representation.invariants (ρ.comp (MulAction.stabilizer G (g • x)).subtype)) =
      Module.finrank k (Representation.invariants (ρ.comp (MulAction.stabilizer G x).subtype)) := by
  rw [stabilizer_smul_eq_stabilizer_map_conj]
  exact finrank_invariants_map_conj ρ _ g
end GroundTheory.ProfCoh
