-- Prove2me | solution 1 for GroundTheory.ProfCoh.tensorHom_unitHom_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T11:58:15.7504+00:00
-- url     : https://prove2.me/submissions/811e96b1-d996-4a6e-88fa-348a7c175513

import Mathlib
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_f2.hex_58.Def_GroundTheory_ProfiniteCohomology_CupProducts_Graded
import Definitions.hex_55.hex_7f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Induced
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_c6.hex_16.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseFormal
import Theorems.hex_42.hex_cf.Thm_GroundTheory_ProfCoh_pairWith_hom_apply
import Theorems.hex_39.hex_5d.Thm_GroundTheory_GroupCoh_rightUnitor_hom_tmul
import Theorems.hex_f5.hex_6b.Thm_GroundTheory_ProfCoh_unitHom_hom_apply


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
attribute [local instance 2000] Rep.hV2
variable {k K : Type u} [CommRing k] [Group K] {A B C : Rep.{u} k K}
namespace GroundTheory.ProfCoh
theorem _root_.solution (μ : A ⊗ B ⟶ C) (b : B) (hb : ∀ g : K, B.ρ g b = b) :
    (𝟙 A ⊗ₘ unitHom B b hb) ≫ μ = (ρ_ A).hom ≫ pairWith μ b hb := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (TensorProduct.ext' fun a (c : k) => ?_))
  change μ.hom (a ⊗ₜ[k] (unitHom B b hb).hom c) = (pairWith μ b hb).hom ((ρ_ A).hom.hom (a ⊗ₜ[k] c))
  rw [unitHom_hom_apply, GroundTheory.GroupCoh.rightUnitor_hom_tmul, pairWith_hom_apply, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul']
end GroundTheory.ProfCoh
