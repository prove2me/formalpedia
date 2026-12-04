-- Prove2me | solution 1 for GroundTheory.ProfCoh.GroupDualityHypotheses.surjective_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:28:53.927828+00:00
-- url     : https://prove2.me/submissions/9bfb4afc-6ed1-455a-9de8-20fb2630c6ab

import Mathlib
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_87.hex_ec.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_TensorHomZmodDualIsoZmodMulPairing
import Definitions.hex_55.hex_7f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Induced
import Definitions.hex_6e.hex_a4.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_CupPairingEvalPairingCohomologyMap
import Definitions.hex_81.hex_e4.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_DeltaPairing
import Definitions.hex_01.hex_e5.Def_GroundTheory_ProfiniteCohomology_Characters
import Definitions.hex_f2.hex_58.Def_GroundTheory_ProfiniteCohomology_CupProducts_Graded
import Definitions.hex_b7.hex_33.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Devissage
import Theorems.hex_9f.hex_96.Thm_P2M_GroundTheory_ProfCoh_dualityMap___9cae79d4c788
import Theorems.hex_95.hex_2b.Thm_GroundTheory_ProfCoh_GroupDualityHypotheses_finite_D
import Theorems.hex_40.hex_50.Thm_GroundTheory_ProfCoh_GroupDualityHypotheses_nsmul_D
import Theorems.hex_0b.hex_6d.Thm_GroundTheory_ProfCoh_GroupDualityHypotheses_exists_devissage
import Theorems.hex_84.hex_e6.Thm_GroundTheory_ProfCoh_GroupDualityHypotheses_bijective_zero
import Theorems.hex_7e.hex_4b.Thm_GroundTheory_ProfCoh_GroupDualityHypotheses_injective_one
import Theorems.hex_e7.hex_95.Thm_GroundTheory_ProfCoh_cohomologyMap_comp
import Theorems.hex_90.hex_6d.Thm_GroundTheory_ProfCoh_dualMap_comp
import Theorems.hex_12.hex_9a.Thm_GroundTheory_ProfCoh_dualShortComplex_shortExact
import Theorems.hex_4d.hex_2b.Thm_GroundTheory_ProfCoh_dualityMap_cohomologyMap
import Theorems.hex_8d.hex_7c.Thm_GroundTheory_ProfCoh_nsmul_cohomology_eq_zero
import Theorems.hex_4a.hex_da.Thm_GroundTheory_ProfCoh_nsmul_dualRep_eq_zero
import Theorems.hex_c6.hex_9f.Thm_GroundTheory_ProfCoh_zmod_exists_comp_eq_of_ker_le
import Theorems.hex_33.hex_0b.Thm_P2M_GroundTheory_ProfCoh_cohomology_exact__5de6903b6f2d
import Theorems.hex_cd.hex_78.Thm_P2M_GroundTheory_ProfCoh_cohomology_exact__bae5173fa4e3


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
open CategoryTheory MonoidalCategory Limits
universe u
attribute [local instance 2000] Rep.hV2
variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
  {n : ℕ} [NeZero n] {D : Rep.{u} (ULift.{u} ℤ) Γ} [IsDiscreteRep D]
  {t : cohomology D 2 →+ ZMod n}
open GroundTheory.ProfCoh.GroupDualityHypotheses
variable (H : GroupDualityHypotheses n D t)
include H
namespace GroundTheory.ProfCoh.GroupDualityHypotheses
theorem _root_.solution (M : Rep.{u} (ULift.{u} ℤ) Γ) [IsDiscreteRep M] [Finite M]
    (hM : ∀ m : M, n • m = 0) : Function.Surjective (dualityMap D (rfl : 1 + 1 = 2) t M) := by
  have := H.finite_D
  obtain ⟨I, Q, _, _, _, _, i, p, w, hS, hnI, hnQ, hI0, hI1⟩ := H.exists_devissage M hM
  let S := ShortComplex.mk i p w
  have hT : (dualShortComplex D S).ShortExact :=
    dualShortComplex_shortExact H.nonempty_addEquiv hS hnI
  intro l
  obtain ⟨v, hv⟩ := hI1.2 (l.comp (cohomologyMap (dualMap D i) 1).hom.toAddMonoidHom)
  have hpv : (cohomologyMap p 1).hom v = 0 := by
    apply (injective_iff_map_eq_zero _).1 (H.injective_one Q hnQ)
    ext y
    rw [dualityMap_cohomologyMap D (rfl : 1 + 1 = 2) t p v y, hv]
    change l ((cohomologyMap (dualMap D p) 1 ≫ cohomologyMap (dualMap D i) 1).hom y) = 0
    rw [← cohomologyMap_comp, ← dualMap_comp, w, dualMap_zero, cohomologyMap_zero]
    exact map_zero l
  obtain ⟨x', hx'⟩ := (ShortComplex.moduleCat_exact_iff _).1 (cohomology_exact₂ hS 1) v hpv
  set ν := l - dualityMap D (rfl : 1 + 1 = 2) t M x' with hν
  have hker : ((δ hT 1 2 rfl).hom.toAddMonoidHom).ker ≤ ν.ker := by
    intro y hy
    obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).1 (cohomology_exact₃ hT 1 2 rfl) y hy
    rw [AddMonoidHom.mem_ker, ← hz, hν, AddMonoidHom.sub_apply, sub_eq_zero]
    change l ((cohomologyMap (dualMap D i) 1).hom z) =
      dualityMap D (rfl : 1 + 1 = 2) t M x' ((cohomologyMap (dualMap D i) 1).hom z)
    rw [← dualityMap_cohomologyMap D (rfl : 1 + 1 = 2) t i x' z]
    change _ = dualityMap D (rfl : 1 + 1 = 2) t I ((cohomologyMap S.f 1).hom x') z
    rw [hx', hv]
    rfl
  obtain ⟨ψ, hψ⟩ := zmod_exists_comp_eq_of_ker_le
    (nsmul_cohomology_eq_zero _ (nsmul_dualRep_eq_zero H.nsmul_D) 2) _ _ hker
  obtain ⟨q, hq⟩ := (H.bijective_zero Q hnQ).2 ψ
  refine ⟨x' - (δ hS 0 1 rfl).hom q, ?_⟩
  ext y
  have e := dualityMap_δ (t := t) hS hT q y
  change dualityMap D (rfl : 1 + 1 = 2) t M ((δ hS 0 1 rfl).hom q) y = _ at e
  rw [map_sub, AddMonoidHom.sub_apply, e, hq, sub_neg_eq_add]
  have hψy : ψ ((δ hT 1 2 rfl).hom y) = ν y := congrArg (fun f => f y) hψ
  change _ + ψ ((δ hT 1 2 rfl).hom y) = l y
  rw [hψy, hν, AddMonoidHom.sub_apply, add_sub_cancel]
end GroundTheory.ProfCoh.GroupDualityHypotheses
