-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.finite_of_semilinear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:11:24.213773+00:00
-- url     : https://prove2.me/submissions/57eb5534-e262-48b2-b6f9-86c1d1a76d67

import Mathlib
import Definitions.hex_e6.hex_ff.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_Annihilator
import Definitions.hex_f1.hex_cc.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackUnit
import Definitions.hex_83.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackCoherent
import Theorems.hex_ce.hex_7d.Thm_GroundTheory_Arith_Etale_openInclLE_left
import Theorems.hex_e1.hex_5d.Thm_GroundTheory_Arith_Etale_openIncl_left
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
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution {R R' M M' : Type*} [CommRing R] [CommRing R'] [AddCommGroup M]
    [Module R M] [AddCommGroup M'] [Module R' M'] (σ : R →+* R') (hσ : Function.Surjective σ)
    (e : M ≃+ M') (he : ∀ (r : R) (m : M), e (r • m) = σ r • e m) [Module.Finite R' M'] :
    Module.Finite R M := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R') (M := M')
  refine ⟨⟨s.image e.symm, ?_⟩⟩
  rw [eq_top_iff]
  intro m _
  have key : ∀ x ∈ Submodule.span R' (s : Set M'),
      e.symm x ∈ Submodule.span R ((s.image e.symm : Finset M) : Set M) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span (by simp only [Finset.coe_image]; exact ⟨y, hy, rfl⟩)
    | zero => simp
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | smul r' y _ hy =>
      obtain ⟨r, rfl⟩ := hσ r'
      have : e.symm (σ r • y) = r • e.symm y := by
        apply e.injective
        rw [he, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
      rw [this]
      exact Submodule.smul_mem _ _ hy
  simpa using key (e m) (hs ▸ Submodule.mem_top)
end GroundTheory.Arith.SchemeCoh
