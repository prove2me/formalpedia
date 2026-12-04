-- Prove2me | solution 1 for GroundTheory.ProfCoh.cupPairing_h0Class
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:09:49.626146+00:00
-- url     : https://prove2.me/submissions/69674f06-123e-454b-abb7-bd2bc4c40786

import Mathlib
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_f2.hex_58.Def_GroundTheory_ProfiniteCohomology_CupProducts_Graded
import Definitions.hex_55.hex_7f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Induced
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_c6.hex_16.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseFormal
import Theorems.hex_47.hex_f5.Thm_GroundTheory_ProfCoh_tensorHom_unitHom_comp
import Theorems.hex_0d.hex_c9.Thm_GroundTheory_ProfCoh_cohomologyMap_cupPairing
import Theorems.hex_59.hex_63.Thm_GroundTheory_ProfCoh_cohomologyMap_rightUnitor_cup_unitClass
import Theorems.hex_8b.hex_6e.Thm_GroundTheory_ProfCoh_cupPairing_apply
import Theorems.hex_04.hex_2c.Thm_GroundTheory_ProfCoh_cupPairing_cohomologyMap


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
variable {k K : Type u} [CommRing k] [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
variable {A B C : Rep.{u} k K} [IsDiscreteRep A] [IsDiscreteRep B] [IsDiscreteRep C]
namespace GroundTheory.ProfCoh
theorem _root_.solution (μ : A ⊗ B ⟶ C) (b : B) (hb : ∀ g : K, B.ρ g b = b) {q : ℕ} (h : q + 0 = q)
    (y : cohomology A q) :
    cupPairing μ h y (h0Class B b hb) = cohomologyMap (pairWith μ b hb) q y := by
  have e := cupPairing_cohomologyMap μ (𝟙 A) (unitHom B b hb) h y unitClass
  rw [cohomologyMap_id] at e
  change cupPairing μ h y (h0Class B b hb) = _ at e
  rw [e, tensorHom_unitHom_comp, ← cohomologyMap_cupPairing, cupPairing_apply,
    cohomologyMap_rightUnitor_cup_unitClass]
end GroundTheory.ProfCoh
