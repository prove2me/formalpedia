-- Prove2me | solution 1 for GroundTheory.ProfCoh.coindDualInv_hom_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T11:18:16.095681+00:00
-- url     : https://prove2.me/submissions/923e7108-c3ab-4b1e-8649-034f59b5e877

import Mathlib
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_28.hex_a0.Def_GroundTheory_ProfiniteCohomology_CupProducts_Projection
import Definitions.hex_88.hex_9d.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_InducedDual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
variable {k Γ : Type u} [CommRing k] [Group Γ] (W : Subgroup Γ) (V : Type u) [AddCommGroup V]
  [Module k V]
variable (D : Rep.{u} k Γ)
namespace GroundTheory.ProfCoh
theorem _root_.solution (l : Rep.coind W.subtype (Rep.trivial k W V) →ₗ[k] D) (x : Γ)
    (a : V) :
    (((coindDualInv W V D).hom l).1 x : V →ₗ[k] D) a =
      D.ρ x (l ((Rep.coind W.subtype (Rep.trivial k W V)).ρ x⁻¹
        ((coindSingle (k := k) W V).hom a))) :=
  rfl
end GroundTheory.ProfCoh
