-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.IsCechShortExact.deltaEquiv_naturality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:18:32.380119+00:00
-- url     : https://prove2.me/submissions/ecbc98dc-f427-4658-b487-f38ee916d49c

import Mathlib
import Definitions.hex_c2.hex_5b.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_Linear
import Definitions.hex_ef.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_CechFunctor
import Theorems.hex_a2.hex_60.Thm_GroundTheory_Arith_SchemeCoh_IsCechShortExact_delta_naturality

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
theorem _root_.solution (hI : CechAcyclic I U) (hI' : CechAcyclic I' U)
    (m : ℕ) (x : cechH Q U (m + 1)) :
    hS'.deltaEquiv hI' m (cechHMap U α₃ (m + 1) x) =
      cechHMap U α₁ (m + 2) (hS.deltaEquiv hI m x) := by
  obtain ⟨σ, hσ, rfl⟩ := exists_cls x
  exact hS.delta_naturality hS' α₁ α₂ α₃ h₁₂ h₂₃ (m + 1) ⟨σ, (mem_cocycles σ).2 hσ⟩
end IsCechShortExact
end GroundTheory.Arith.SchemeCoh
