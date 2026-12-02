-- Prove2me | solution 1 for GroundTheory.ProfCoh.map_invariants_funTensorEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T15:54:41.434043+00:00
-- url     : https://prove2.me/submissions/9fd4c01b-c228-44b7-a02c-ddec94c4e508

import Mathlib
import Definitions.hex_41.hex_fa.Def_GroundTheory_GlobalFields_HerbrandQuotients_SUnitsPerm
import Definitions.hex_ee.hex_f8.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_CoprimeTwist
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_ae.hex_02.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_OrbitInvariants
import Theorems.hex_86.hex_8f.Thm_GroundTheory_ProfCoh_funTensorEquiv_tprod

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
theorem _root_.solution :
    ((GroundTheory.Global.funPermRep k Γ X).tprod σ).invariants.map
        (funTensorEquiv (k := k) (X := X) (N := N) : (X → k) ⊗[k] N →ₗ[k] (X → N)) =
      equivariantFunctions (X := X) σ := by
  ext F
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨t, ht, rfl⟩ g x
    have h := congrFun (congrArg funTensorEquiv (ht g)) (g • x)
    change funTensorEquiv t (g • x) = σ g (funTensorEquiv t x)
    rw [funTensorEquiv_tprod, inv_smul_smul] at h
    exact h.symm
  · intro hF
    refine ⟨funTensorEquiv.symm F, fun g => funTensorEquiv.injective ?_, funTensorEquiv.apply_symm_apply F⟩
    funext x
    rw [funTensorEquiv_tprod, LinearEquiv.apply_symm_apply, ← hF, smul_inv_smul]
end GroundTheory.ProfCoh
