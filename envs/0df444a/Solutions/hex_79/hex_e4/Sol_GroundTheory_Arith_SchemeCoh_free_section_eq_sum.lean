-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.free_section_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:36:42.585372+00:00
-- url     : https://prove2.me/submissions/6216c13e-3df9-4cca-800b-1abe19c8ffb9

import Mathlib
import Definitions.hex_5d.hex_a7.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_Generation
import Definitions.hex_b6.hex_79.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionPush
import Theorems.hex_f5.hex_40.Thm_P2M_GroundTheory_Arith_SchemeCoh_sum_val_app__75b77dc68dd3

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
theorem _root_.solution {κ : Type u} [Fintype κ] (W : Y.Opens)
    (z : (SheafOfModules.free (R := Y.ringCatSheaf) κ).val.obj (op W)) :
    ∃ c : κ → Γ(Y, W), z = ∑ k, (SheafOfModules.ιFree (R := Y.ringCatSheaf) k).val.app (op W)
      (c k) := by
  let b := Bicone.ofColimitCocone (colimit.isColimit
    (Discrete.functor fun _ : κ => SheafOfModules.unit Y.ringCatSheaf))
  have hb : b.IsBilimit := biconeIsBilimitOfColimitCoconeOfIsColimit (colimit.isColimit _)
  have h := congrArg (fun φ => φ.val.app (op W) z) (IsBilimit.total hb)
  have h2 := sum_val_app' Finset.univ (fun j => b.π j ≫ b.ι j) W z
  exact ⟨fun k => (b.π k).val.app (op W) z, h.symm.trans h2⟩
end GroundTheory.Arith.SchemeCoh
