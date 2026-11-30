-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.pullRel_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:46:42.308617+00:00
-- url     : https://prove2.me/submissions/d68aa0e9-682f-4f9c-b56e-5b3badf4e727

import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_ef.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtPull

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution {L : LB A.left} {a : ℤ} {T T' : Over S} {h : T' ⊗ A ⟶ T ⊗ A} {hh : h ≫ snd T A = snd T' A}
    {s : LB.Sec (LPow A L a T)} {s' : LB.Sec (LPow A L a T')} (H : IsPullSec A L a h hh s s') : PullRel L a h s s' := by
  intro Z r z j hz
  rw [H j]
  have hz1 : r z ∈ h.left ⁻¹ᵁ (LPow A L a T).U j := chart_le_res A L h hh a j hz
  have hz2 : (r ≫ h.left) z ∈ (LPow A L a T).U j := by
    first
      | exact hz1
      | simpa using hz1
  unfold gs
  rw [dif_pos hz, dif_pos hz2]
  have k1 := congrArg (fun g => g.hom (((T' ⊗ A).left.presheaf.map
    (homOfLE (chart_le_res A L h hh a j)).op).hom ((h.left.app _).hom (s.f j))))
    (Scheme.Hom.germ_stalkMap r _ z hz)
  have k2 := congrArg (fun g => g.hom ((h.left.app _).hom (s.f j))) (Scheme.Hom.germ_stalkMap r _ z hz1)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at k1 k2
  rw [← k1]
  erw [TopCat.Presheaf.germ_res_apply]
  exact k2
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
