-- Prove2me | solution 1 for P2M_GroundTheory_Arith_SchemeCoh_H___naturality_5bd251632428
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T07:11:06.02868+00:00
-- url     : https://prove2.me/submissions/2bcdcb3b-3a93-4c3c-8f0e-b45701a2e1cd

import Mathlib
import Definitions.hex_c2.hex_5b.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_Linear
import Definitions.hex_ef.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_CechFunctor
import Theorems.hex_17.hex_65.Thm_P2M_GroundTheory_Arith_SchemeCoh_H___apply_db07d4b535cc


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
variable [HasExt.{w'} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
  {S S' : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
  (hS : S.ShortExact) (hS' : S'.ShortExact) (α : S ⟶ S')
namespace GroundTheory.Arith.SchemeCoh
namespace H
theorem _root_.solution (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) (x : Sheaf.H.{w'} S.X₃ n₀) :
    H.δ hS' n₀ n₁ h (Sheaf.H.map α.τ₃ n₀ x) = Sheaf.H.map α.τ₁ n₁ (H.δ hS n₀ n₁ h x) := by
  rw [H.δ_apply, H.δ_apply, Sheaf.H.map_apply, Sheaf.H.map_apply,
    Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero,
    ShortComplex.ShortExact.extClass_naturality hS hS' α]
end H
end GroundTheory.Arith.SchemeCoh
