-- Prove2me | solution 1 for GlobalTheory.ChangeRing.cmp_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:19:05.380324+00:00
-- url     : https://prove2.me/submissions/1c25ca7b-d074-49e1-a64a-9ed7653a796b

import Mathlib
import Definitions.hex_6e.hex_80.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsGrothendieckAbelianPresheaf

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
namespace GlobalTheory.ChangeRing
theorem _root_.solution (T : Cᵒᵖ ⥤ Type 1) (G : Sheaf J (ModuleCat.{1} S)) (n : ℕ) (y : Ext.{1} ((freeSheaf J S).obj T) G n) :
    cmp J f T G n y = (Ext.mk₀ (freeUnit J f T)).comp (y.mapExactFunctor (res J f)) (zero_add n) := rfl
end GlobalTheory.ChangeRing
