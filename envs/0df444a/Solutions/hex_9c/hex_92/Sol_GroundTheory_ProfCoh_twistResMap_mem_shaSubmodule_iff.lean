-- Prove2me | solution 1 for GroundTheory.ProfCoh.twistResMap_mem_shaSubmodule_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:11:02.985517+00:00
-- url     : https://prove2.me/submissions/4ef23592-7a36-4742-a3f7-8bc49cabc3a0

import Mathlib
import Definitions.hex_de.hex_75.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ShaDescent
import Definitions.hex_ee.hex_f8.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_CoprimeTwist
import Definitions.hex_65.hex_8b.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_AdditiveInvariants
import Definitions.hex_31.hex_bc.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ShaTwist
import Theorems.hex_75.hex_45.Thm_GroundTheory_ProfCoh_sum_coordTensor_tmul
import Theorems.hex_35.hex_39.Thm_GroundTheory_ProfCoh_cohomologyMap_resTensorFormMor_coord_twistResMap
import Theorems.hex_6e.hex_62.Thm_GroundTheory_ProfCoh_cohomologyMap_mem_shaSubmodule
import Theorems.hex_ba.hex_0e.Thm_GroundTheory_ProfCoh_twistResMap_tmul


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
open CategoryTheory MonoidalCategory Representation
universe u
noncomputable section
variable {k G : Type u} [Field k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)]
  (Q : Subgroup G) (ψ : ∀ v, Hv v →ₜ* Q) (T M : Rep.{u} k G) [IsDiscreteRep T] [IsDiscreteRep M]
  (hM : ∀ (g : Q) (m : M), M.ρ g m = m) {ιb : Type*} [Fintype ιb] (b : Module.Basis ιb k M)
namespace GroundTheory.ProfCoh
theorem _root_.solution (n : ℕ)
    (z : TensorProduct k (cohomology (Rep.res Q.subtype T) n) M) :
    twistResMap Q T M hM n z ∈ shaSubmodule ψ (Rep.res Q.subtype (T ⊗ M)) n ↔
      ∀ i, coordTensor b i z ∈ shaSubmodule ψ (Rep.res Q.subtype T) n := by
  constructor
  · intro h i
    rw [← cohomologyMap_resTensorFormMor_coord_twistResMap Q T M hM b n i z]
    exact cohomologyMap_mem_shaSubmodule ψ _ h
  · intro h
    rw [← sum_coordTensor_tmul b z, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [twistResMap_tmul]
    exact cohomologyMap_mem_shaSubmodule ψ _ (h i)
end GroundTheory.ProfCoh
