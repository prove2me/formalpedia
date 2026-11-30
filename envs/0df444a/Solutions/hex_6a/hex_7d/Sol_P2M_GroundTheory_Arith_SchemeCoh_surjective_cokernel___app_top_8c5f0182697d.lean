-- Prove2me | solution 1 for P2M_GroundTheory_Arith_SchemeCoh_surjective_cokernel___app_top_8c5f0182697d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:04:24.431712+00:00
-- url     : https://prove2.me/submissions/40cf82b0-535c-4c9d-b9fe-7c9062b685bd

import Mathlib
import Definitions.hex_e1.hex_65.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SupportMore
import Definitions.hex_dd.hex_df.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CokernelCoherent
import Theorems.hex_da.hex_6b.Thm_GroundTheory_Arith_SchemeCoh_cokernelTildeIso_comm
import Theorems.hex_ce.hex_7d.Thm_GroundTheory_Arith_Etale_openInclLE_left
import Theorems.hex_e1.hex_5d.Thm_GroundTheory_Arith_Etale_openIncl_left
import Theorems.hex_73.hex_bf.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_awayDegEquiv_apply
import Theorems.hex_d1.hex_db.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_add
import Theorems.hex_20.hex_73.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_ofL
import Theorems.hex_9a.hex_8c.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_sub
import Theorems.hex_a7.hex_26.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_zero
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Etale.openInclLE_left
attribute [local simp] GroundTheory.Arith.Etale.openIncl_left
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.awayDegEquiv_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_ofL
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {R : CommRingCat.{u}} {M N : (Spec (.of R)).Modules} (ψ : M ⟶ N)
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution [M.IsQuasicoherent] [N.IsQuasicoherent] :
    Function.Surjective ((cokernel.π ψ).app ⊤) := by
  have hM : IsIso M.fromTildeΓ := inferInstance
  have hN : IsIso N.fromTildeΓ := inferInstance
  set Q := cokernel (moduleSpecΓFunctor.map ψ)
  set q := cokernel.π (moduleSpecΓFunctor.map ψ)
  have hq : Function.Surjective q := (ModuleCat.epi_iff_surjective q).1 inferInstance
  have h1 : Function.Surjective (((tilde.functor R).map q).app ⊤) := by
    have e := tilde.toOpen_map_app q ⊤
    intro y
    obtain ⟨y', rfl⟩ := (ConcreteCategory.bijective_of_isIso (tilde.toOpen Q ⊤)).2 y
    obtain ⟨z, rfl⟩ := hq y'
    refine ⟨tilde.toOpen _ ⊤ z, ?_⟩
    have := congrArg (fun g => g.hom z) e
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    exact this
  have h2 : ∀ x, (cokernelTildeIso ψ hM hN).hom.app ⊤ (((tilde.functor R).map q).app ⊤ x) =
      (cokernel.π ψ).app ⊤ (N.fromTildeΓ.app ⊤ x) := fun x => by
    have := congrArg (fun g => (g.app ⊤) x) (cokernelTildeIso_comm ψ hM hN)
    exact this
  intro y
  obtain ⟨x, hx⟩ := ((ConcreteCategory.bijective_of_isIso
    ((cokernelTildeIso ψ hM hN).hom.app ⊤)).2.comp h1) y
  exact ⟨N.fromTildeΓ.app ⊤ x, (h2 x).symm.trans hx⟩
end GroundTheory.Arith.SchemeCoh
