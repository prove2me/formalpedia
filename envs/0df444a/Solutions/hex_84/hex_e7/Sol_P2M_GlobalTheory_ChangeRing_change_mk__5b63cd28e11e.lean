-- Prove2me | solution 1 for P2M_GlobalTheory_ChangeRing_change_mk__5b63cd28e11e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:22:39.417631+00:00
-- url     : https://prove2.me/submissions/f49e8e5c-50dc-4b13-97d5-628416c89e34

import Mathlib
import Definitions.hex_6e.hex_80.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsGrothendieckAbelianPresheaf
import Theorems.hex_ab.hex_c1.Thm_GlobalTheory_ChangeRing_cmp_apply
import Theorems.hex_fc.hex_91.Thm_GlobalTheory_ChangeRing_cmp_change

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite Abelian
open GlobalTheory GlobalTheory.ChangeRing
universe w w' w'' v₁ v₂ v₃ u₁ u₂ u₃
variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
attribute [local instance] Ext.subsingleton_of_injective
attribute [local instance] isGrothendieckAbelian_sheaf
variable {R S : Type 1} [CommRing R] [CommRing S] (f : R →+* S)
variable {F F' : Sheaf J (ModuleCat.{1} R)} {G G' : Sheaf J (ModuleCat.{1} S)}
namespace GlobalTheory.ChangeRing
theorem _root_.solution (u : F ⟶ (res J f).obj G) (T : Cᵒᵖ ⥤ Type 1) (g : (freeSheaf J R).obj T ⟶ F) :
    change J f u T 0 (Ext.mk₀ g) = Ext.mk₀ ((resEquiv J f T G).symm (g ≫ u)) := by
  apply (cmp J f T G 0).injective
  rw [cmp_change, cmp_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, freeUnit_comp,
    Equiv.apply_symm_apply]
end GlobalTheory.ChangeRing
