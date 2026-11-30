-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.exists_generatingSections_of_pushforward_of_isAffineHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:36:04.041056+00:00
-- url     : https://prove2.me/submissions/486c8c56-1781-4066-988b-d4c6da95ac80

import Mathlib
import Definitions.hex_5d.hex_a7.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_Generation
import Definitions.hex_b6.hex_79.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionPush
import Theorems.hex_89.hex_01.Thm_GroundTheory_Arith_SchemeCoh_isQuasicoherent_pushforward_of_isAffineHom
import Theorems.hex_fb.hex_65.Thm_GroundTheory_Arith_SchemeCoh_span_eq_top_of_generatingSections
import Theorems.hex_99.hex_00.Thm_GroundTheory_Arith_SchemeCoh_exists_generatingSections


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
universe u
noncomputable section
variable {X Y : Scheme.{u}}
variable (i : X ⟶ Y)
attribute [local instance] Abelian.hasFiniteBiproducts
variable {Y : Scheme.{u}}
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution {X : Scheme.{u}} (i : X ⟶ Y)
    [IsAffineHom i] (M : X.Modules) [M.IsQuasicoherent]
    (h : ∃ σ : ((Scheme.Modules.pushforward i).obj M).GeneratingSections, σ.IsFiniteType) :
    ∃ σ : M.GeneratingSections, σ.IsFiniteType := by
  obtain ⟨σ, hσ⟩ := h
  have : Finite σ.I := hσ.finite
  have := isQuasicoherent_pushforward_of_isAffineHom i M
  refine exists_generatingSections M (fun U : Y.affineOpens => i ⁻¹ᵁ (U : Y.Opens))
    (fun U => U.2.preimage i) ?_ (κ := σ.I)
    (fun k => (show Γ(M, ⊤) from (σ.s k).val (op ⊤))) (fun U => ?_)
  · rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top]
    rfl
  · have hY := span_eq_top_of_generatingSections _ σ U.2
    rw [eq_top_iff]
    intro m _
    have key : ∀ z : Γ((Scheme.Modules.pushforward i).obj M, U), z ∈ Submodule.span Γ(Y, U)
        (Set.range fun k => resF ((Scheme.Modules.pushforward i).obj M) (le_top : (U : Y.Opens) ≤ ⊤)
          (show Γ((Scheme.Modules.pushforward i).obj M, ⊤) from (σ.s k).val (op ⊤))) →
        (show Γ(M, i ⁻¹ᵁ (U : Y.Opens)) from z) ∈ Submodule.span Γ(X, i ⁻¹ᵁ (U : Y.Opens))
          (Set.range fun k => resF M (le_top : i ⁻¹ᵁ (U : Y.Opens) ≤ ⊤)
            (show Γ(M, ⊤) from (σ.s k).val (op ⊤))) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, rfl⟩ := hx
        exact Submodule.subset_span ⟨k, rfl⟩
      | zero => exact Submodule.zero_mem _
      | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
      | smul c x _ hx => exact Submodule.smul_mem _ (i.app U c) hx
    exact key m (by rw [hY]; exact Submodule.mem_top)
end GroundTheory.Arith.SchemeCoh
