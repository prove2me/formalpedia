-- Prove2me | solution 1 for GroundTheory.ProfCoh.zmodMulPairingRight_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T00:29:43.043803+00:00
-- url     : https://prove2.me/submissions/fc60ae95-2533-41cf-9c6d-d5396a954e28

import Mathlib
import Definitions.hex_55.hex_a2.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseTransport
import Definitions.hex_5a.hex_5b.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChange
import Definitions.hex_2b.hex_29.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_IsDiscreteRepResHomCoindRes
import Definitions.hex_6a.hex_0f.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseTransportGS
import Theorems.hex_c6.hex_7f.Thm_GroundTheory_Global_IdeleClassLimit_hom_ext
import Theorems.hex_ac.hex_43.Thm_GroundTheory_ProfCoh_IsUnramifiedOutside_map
import Theorems.hex_24.hex_c1.Thm_GroundTheory_ProfCoh_zmodMulPairing_tmul
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.ProfCoh.zmodMulPairing_tmul



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open IsDedekindDomain NumberField CategoryTheory MonoidalCategory
universe u
noncomputable section
attribute [local instance 2000] Rep.hV2
variable {G G' : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group G']
  [TopologicalSpace G'] [IsTopologicalGroup G'] (θ : G ≃ₜ* G')
omit [IsTopologicalGroup G] [IsTopologicalGroup G']
namespace GroundTheory.ProfCoh
theorem _root_.solution (n : ℕ) {D' : Rep.{u} (ULift.{u} ℤ) G'} {D : Rep.{u} (ULift.{u} ℤ) G}
    (hD' : ∀ d : D', n • d = 0) (hD : ∀ d : D, n • d = 0) (f : Rep.res θ.toMulEquiv.toMonoidHom D' ⟶ D) :
    (Rep.resFunctor θ.toMulEquiv.toMonoidHom).map (zmodMulPairingRight n D' hD') ≫ f =
      resTensorHom θ.toMulEquiv.toMonoidHom f (zmodRepResIso θ n).hom ≫ zmodMulPairingRight n D hD := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply TensorProduct.ext'
  intro d a
  obtain ⟨a⟩ := a
  change f.hom ((zmodMulPairing n D' hD').hom ((ULift.up a : zmodRep.{u} G' n) ⊗ₜ[ULift.{u} ℤ] (d : D') :
      (zmodRep.{u} G' n ⊗ D' : Rep _ _))) =
    (zmodMulPairing n D hD).hom ((ULift.up a : zmodRep.{u} G n) ⊗ₜ[ULift.{u} ℤ] f.hom d :
      (zmodRep.{u} G n ⊗ D : Rep _ _))
  rw [zmodMulPairing_tmul, zmodMulPairing_tmul]
  exact map_zsmul f.hom.toLinearMap.toAddMonoidHom _ _
end GroundTheory.ProfCoh
