-- Prove2me | solution 1 for GroundTheory.ProfCoh.coindDualHom_hom_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T11:18:13.974528+00:00
-- url     : https://prove2.me/submissions/373485a5-c1bb-4e50-975a-60d5dcc5d36f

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
variable [W.FiniteIndex]
attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex
namespace GroundTheory.ProfCoh
theorem _root_.solution
    (μ : Rep.coind W.subtype (dualRep (Rep.res W.subtype D) (Rep.trivial k W V)))
    (f : Rep.coind W.subtype (Rep.trivial k W V)) :
    ((coindDualHom W V D).hom μ : Rep.coind W.subtype (Rep.trivial k W V) →ₗ[k] D) f =
      (coindTrace W D).hom ((coindDualPairing W V D).hom (f ⊗ₜ[k] μ)) :=
  rfl
end GroundTheory.ProfCoh
