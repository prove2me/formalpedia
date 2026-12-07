-- Prove2me | solution 2 for GroundTheory.Automorphic.Whittaker.mem_equivariantFunctionals
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:49:40.245293+00:00
-- url     : https://prove2.me/submissions/26385776-03e6-4400-b053-2544efaf7578

import Mathlib
import Definitions.hex_35.hex_7c.Def_GroundTheory_AutomorphicForms_HeckeAlgebra
import Definitions.hex_f6.hex_23.Def_GroundTheory_AutomorphicForms_SmoothRepContragredient
import Definitions.hex_69.hex_7e.Def_GroundTheory_AutomorphicForms_SmoothRepSchur
import Definitions.hex_1d.hex_13.Def_GroundTheory_AutomorphicForms_WhittakerCriterion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Whittaker
open Set Filter Topology MeasureTheory
variable {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
theorem solution {ρ : Representation ℂ G V} {H : Subgroup G} {χ : H → ℂ}
    {ℓ : Module.Dual ℂ V} :
    ℓ ∈ equivariantFunctionals ρ χ ↔ ∀ h : H, ∀ v, ℓ (ρ h v) = χ h * ℓ v := by 
  exact Iff.rfl
