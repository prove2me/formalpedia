-- Prove2me | solution 1 for GroundTheory.ProfCoh.finrank_invariants_funPermRep_tprod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T15:56:14.750497+00:00
-- url     : https://prove2.me/submissions/f92a6417-fe7f-4d70-b8cc-c8a8247738cc

import Mathlib
import Definitions.hex_41.hex_fa.Def_GroundTheory_GlobalFields_HerbrandQuotients_SUnitsPerm
import Definitions.hex_ee.hex_f8.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_CoprimeTwist
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_ae.hex_02.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_OrbitInvariants
import Theorems.hex_66.hex_b7.Thm_GroundTheory_ProfCoh_map_invariants_funTensorEquiv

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
variable {k Γ X N : Type*} [Field k] [Group Γ] [MulAction Γ X] [AddCommGroup N] [Module k N]
  (σ : Representation k Γ N)
variable [Fintype X] [DecidableEq X]
namespace GroundTheory.ProfCoh
theorem _root_.solution [FiniteDimensional k N]
    [Fintype (orbitRel.Quotient Γ X)] :
    Module.finrank k ((GroundTheory.Global.funPermRep k Γ X).tprod σ).invariants =
      ∑ ω : orbitRel.Quotient Γ X, Module.finrank k (Representation.invariants (σ.comp (MulAction.stabilizer Γ ω.out).subtype)) := by
  rw [← LinearEquiv.finrank_map_eq (funTensorEquiv (k := k) (X := X) (N := N)), map_invariants_funTensorEquiv,
    (equivariantFunctionsEquivPi σ).finrank_eq, Module.finrank_pi_fintype]
end GroundTheory.ProfCoh
