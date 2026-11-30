-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.IsCechShortExact.delta_naturality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:59:01.268857+00:00
-- url     : https://prove2.me/submissions/bb2802d3-7920-4d08-8f7c-bd1d32b19666

import Mathlib
import Definitions.hex_c2.hex_5b.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_Linear
import Definitions.hex_ef.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_CechFunctor
import Theorems.hex_d2.hex_18.Thm_GroundTheory_Arith_SchemeCoh_push_comp
import Theorems.hex_1a.hex_7d.Thm_GroundTheory_Arith_SchemeCoh_push_d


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
noncomputable section
open CategoryTheory Opposite TopologicalSpace Limits Abelian AlgebraicGeometry
universe w w' u
variable {X : TopCat.{u}} {ι : Type w} (U : ι → Opens X)
variable {F I Q F' I' Q' : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}} {f : F ⟶ I} {g : I ⟶ Q}
  {f' : F' ⟶ I'} {g' : I' ⟶ Q'} {U}
  (hS : IsCechShortExact U f g) (hS' : IsCechShortExact U f' g')
  (α₁ : F ⟶ F') (α₂ : I ⟶ I') (α₃ : Q ⟶ Q') (h₁₂ : f ≫ α₂ = α₁ ≫ f') (h₂₃ : g ≫ α₃ = α₂ ≫ g')
include h₁₂ h₂₃
namespace GroundTheory.Arith.SchemeCoh
namespace IsCechShortExact
theorem _root_.solution (n : ℕ) (σ : cocycles Q U n) :
    hS'.delta n (cocyclesMap U α₃ n σ) = cechHMap U α₁ (n + 1) (hS.delta n σ) := by
  obtain ⟨τ, ρ, hρ, hτ, hρτ, hc⟩ := hS.delta_spec n σ
  rw [hc, cechHMap_cls]
  refine hS'.deltaRel_unique (hS'.delta_spec n _) ⟨push U α₂ n τ, push U α₁ (n + 1) ρ, _, ?_, ?_, rfl⟩
  · change push U g' n (push U α₂ n τ) = push U α₃ n σ.1
    rw [push_comp, ← h₂₃, ← push_comp, hτ]
  · rw [push_comp, ← h₁₂, ← push_comp, hρτ, push_d]
end IsCechShortExact
end GroundTheory.Arith.SchemeCoh
