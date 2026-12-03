-- Prove2me | solution 1 for GlobalTheory.Published.DeRhamVectorExtension.Family.Natural.primPull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:51:22.163768+00:00
-- url     : https://prove2.me/submissions/7765db68-f0c3-4d50-a23b-9434ec7a1450

import Mathlib
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_1d.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DeRhamVectorExtension_93df79d54dfc125a
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme)
open GlobalTheory.Cris (dp0)
open GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Published.DeRhamVectorExtension
variable {p : ℕ} {e : Family p} {R : Type} [CommRing R] (hR : IsNilpotent (p : R))
  {A B : Over (Sp R)} [GrpObj A] [GrpObj B] (hA : IsAbelianScheme A) (hB : IsAbelianScheme B)
  {G H : PDivGroup p R} (t : G.TorsionTower A) (u : H.TorsionTower B)
variable [Fact p.Prime]
namespace GlobalTheory.Published.DeRhamVectorExtension
namespace Family.Natural
theorem _root_.solution (he : e.Natural) (f : A ⟶ B) [IsMonHom f] (c : primDR B) :
    e hR hA t (primPull (dp0 R) (𝟙 _) f c) = PDivGroup.rigExtMap (t.map u f) (e hR hB u c) := by
  have k := he hR hR hB hA u t (PDiv.grpMor_of_hom f) c
  rw [← PDivGroup.SemiHom.ofHom_rig]
  exact k
end Family.Natural
end GlobalTheory.Published.DeRhamVectorExtension
